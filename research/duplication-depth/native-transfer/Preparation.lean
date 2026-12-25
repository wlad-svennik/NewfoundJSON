import CheckTime
namespace Depth.Fast

/-- Count comparisons, list cells and visits. Names and machine indices
    are charged separately from the number of operations on them. -/
def namesCost : Pattern → Nat
  | .name _ | .endp => 1
  | .tuple _ p => 1+namesCost p
  | .next _ p q => 1+namesCost p+namesCost q+p.names.length

def bindCost (u : Uses) : Pattern → Nat
  | .name _ => 1+2*u.length
  | .endp => 1
  | .tuple _ p => 1+bindCost u p
  | .next _ p q => 1+bindCost u p+bindCost u q

theorem names_small (p : Pattern) : p.names.length ≤ p.size := by
  induction p <;> simp only [Pattern.names,Pattern.size,List.length_append,List.length_nil,List.length_cons] <;> omega

theorem name_cost {p : Pattern} {n} (h : p.size ≤ n) :
    namesCost p ≤ (1+n)*p.size := by
  induction p with
  | tuple _ p i =>
    rw [Pattern.size] at h;have := i (by omega)
    rw [namesCost,Pattern.size,Nat.mul_add,Nat.mul_one];omega
  | next _ p q i j =>
    rw [Pattern.size] at h
    have := names_small p;have a := i (by omega);have b := j (by omega)
    simp only [namesCost,Pattern.size,Nat.mul_add,Nat.mul_one];omega
  | _ => simp [namesCost,Pattern.size]

theorem bind_cost (u : Uses) (p : Pattern) : bindCost u p ≤ (1+2*u.length)*p.size := by
  induction p <;> simp only [bindCost,Pattern.size,Nat.mul_add,Nat.mul_one] <;> omega

def withoutCost (u : Uses) (p : Pattern) :=
  1+u.length*(1+namesCost p+p.names.length)
def usesTime : Expr → Nat
  | .lam _ p b => usesTime b+withoutCost b.uses p
  | .app _ a b | .arith _ a b | .cell _ a b => 1+usesTime a+usesTime b+a.uses.length
  | .array _ _ x | .obj _ x => 1+usesTime x
  | _ => 1

def useRate (n : Nat) := 2+n+n*(1+(1+n)*n+n)

theorem without_time {p : Pattern} {b n} (h : p.size ≤ n) (l : span b ≤ n) :
    withoutCost b.uses p ≤ useRate n := by
  have a := Nat.le_trans (name_cost h) (Nat.mul_le_mul_left _ h)
  have q := Nat.mul_le_mul (Nat.le_trans (uses_span b) l)
    (Nat.add_le_add (Nat.add_le_add_left a 1) (Nat.le_trans (names_small p) h))
  unfold useRate withoutCost;omega

theorem use_time {e n} (h : span e ≤ n) : usesTime e ≤ useRate n*span e := by
  have rate : 1+n ≤ useRate n := by unfold useRate;omega
  induction e with
  | lam i p b ih =>
    rw [span] at h
    have a := without_time (p:=p) (b:=b) (n:=n) (by omega) (by omega)
    have z := ih (by omega)
    simp only [usesTime,span,Nat.mul_add,Nat.mul_one];omega
  | app _ a b i j | arith _ a b i j | cell _ a b i j =>
    rw [span] at h;have := uses_span a
    have x := i (by omega);have y := j (by omega)
    simp only [usesTime,span,Nat.mul_add,Nat.mul_one];omega
  | array _ _ a i | obj _ a i =>
    rw [span] at h;have := i (by omega)
    simp only [usesTime,span,Nat.mul_add,Nat.mul_one];omega
  | _ => simp only [usesTime,span,Nat.mul_one];omega

/-- Lowering constructs a skeleton for each lambda. Include rescanning
    its body for the latent reserve and each captured occurrence. -/
def skeletonTime : Expr → Nat
  | .lam _ p b => 3+skeletonTime b+cells b.skeleton+usesTime b+withoutCost b.uses p+2*b.uses.length
  | .app _ a b | .arith _ a b | .cell _ a b => 1+skeletonTime a+skeletonTime b
  | .array _ _ x | .obj _ x => 1+skeletonTime x
  | _ => 2
def shapeRate (n : Nat) := 3+4*(n*n)+useRate n*n+useRate n+2*n

theorem mass_le {e n} (h : span e ≤ n) : total e ≤ 4*(n*n) :=
  Nat.le_trans (total_bound e) (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h))

theorem shape_time {e n} (h : span e ≤ n) :
    skeletonTime e ≤ shapeRate n*span e := by
  have rate : 2 ≤ shapeRate n := by unfold shapeRate;omega
  induction e with
  | lam i p b ih =>
    rw [span] at h
    have l : span b ≤ n := by omega
    have a := without_time (p:=p) (by omega) l
    have q := Nat.le_trans (use_time l) (Nat.mul_le_mul_left _ l)
    have r := mass_le l;unfold total at r
    have z := ih l;have := uses_span b
    have k : 3+cells b.skeleton+usesTime b+withoutCost b.uses p+2*b.uses.length ≤ shapeRate n := by
      unfold shapeRate;omega
    simp only [skeletonTime,span,Nat.mul_add,Nat.mul_one];omega
  | app _ a b i j | arith _ a b i j | cell _ a b i j =>
    rw [span] at h
    have x := i (by omega);have y := j (by omega)
    simp only [skeletonTime,span,Nat.mul_add,Nat.mul_one];omega
  | array _ _ a i | obj _ a i =>
    rw [span] at h;have := i (by omega)
    simp only [skeletonTime,span,Nat.mul_add,Nat.mul_one];omega
  | _ => simp only [skeletonTime,span,Nat.mul_one];omega

/-- Charge all list appends, including those for position lists, and a
    full pairwise duplicate check even if a duplicate is found early. -/
def headers : Expr → Nat
  | .lam _ p b => 5+headers b+namesCost p+p.size*p.size+usesTime b+bindCost b.uses p+skeletonTime b
  | .app _ a b | .arith _ a b | .cell _ a b => 3+headers a+headers b+2*span a
  | .array _ _ x | .obj _ x => 3+headers x
  | _ => 6

def headerRate (n : Nat) :=
  6+2*n+(1+n)*n+n*n+useRate n*n+(1+2*n)*n+shapeRate n*n

theorem header_time {e n} (h : span e ≤ n) : headers e ≤ headerRate n*span e := by
  have rate : 6+2*n ≤ headerRate n := by unfold headerRate;omega
  induction e with
  | lam i p b ih =>
    rw [span] at h
    have l : span b ≤ n := by omega
    have j : p.size ≤ n := by omega
    have a := Nat.le_trans (name_cost j) (Nat.mul_le_mul_left _ j)
    have q := Nat.le_trans (use_time l) (Nat.mul_le_mul_left _ l)
    have r := Nat.le_trans (shape_time l) (Nat.mul_le_mul_left _ l)
    have s := Nat.mul_le_mul j j
    have k := Nat.le_trans (bind_cost b.uses p)
      (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_trans (uses_span b) l)) 1) j)
    have z := ih l
    simp only [headers,span,Nat.mul_add,Nat.mul_one];unfold headerRate at *;omega
  | app _ a b i j | arith _ a b i j | cell _ a b i j =>
    rw [span] at h
    have x := i (by omega);have y := j (by omega)
    simp only [headers,span,Nat.mul_add,Nat.mul_one];omega
  | array _ _ a i | obj _ a i =>
    rw [span] at h;have := i (by omega)
    simp only [headers,span,Nat.mul_add,Nat.mul_one];omega
  | _ => simp only [headers,span,Nat.mul_one];omega

def prepare (e : Expr) := usesTime e+headers e+span e*span e+skeletonTime e+5*total e
def prepareRate (n : Nat) := useRate n*n+headerRate n*n+n*n+shapeRate n*n+5*(4*(n*n))
theorem prepare_time {e n} (h : span e ≤ n) : prepare e ≤ prepareRate n :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans (use_time h) (Nat.mul_le_mul_left _ h))
    (Nat.le_trans (header_time h) (Nat.mul_le_mul_left _ h))) (Nat.mul_le_mul h h))
    (Nat.le_trans (shape_time h) (Nat.mul_le_mul_left _ h))) (Nat.mul_le_mul_left _ (mass_le h))

#print axioms prepare_time
end Depth.Fast
