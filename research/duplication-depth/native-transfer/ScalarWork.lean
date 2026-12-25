import NumericWork
namespace Carry.Bit
open Bridge

def both (fee : Num.Q → Nat) (M : Nat) (x y : E) (mode : Bool) : Nat :=
  let a := get M x mode
  let b := get M y mode
  a.2+b.2+match a.1,b.1 with
    | .ok u,.ok v =>
      (products (word M) u v).2+((results u v).map (outTime fee (4*word M))).sum
    | _,_ => 0

def bothPrice (F M : Nat) :=
  fetchPrice M+fetchPrice M+(productPrice (word M)+4*outPrice F (4*word M))

theorem sum_bound {α : Type} {cost : α → Nat} {xs : List α} {M}
    (h : ∀ x ∈ xs, cost x ≤ M) : (xs.map cost).sum ≤ xs.length*M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (cost x)]
    exact Nat.add_le_add (ih fun z m => h z (.tail _ m)) (h x (.head _))

theorem pair_time {fee F M x y} (f : FormatBound fee F)
    (a : bytes x ≤ M) (b : bytes y ≤ M) (mode) : both fee M x y mode ≤ bothPrice F M := by
  have l := fetch mode a;have r := fetch mode b
  unfold both bothPrice
  refine Nat.add_le_add (Nat.add_le_add l.2.1 r.2.1) ?_
  split
  · rename_i u v hu hv
    have p := l.2.2 _ hu;have q := r.2.2 _ hv
    exact Nat.add_le_add (Nat.le_of_eq (products_ok p q).2)
      (sum_bound (xs:=results u v) (cost:=outTime fee (4*word M))
        (fun z k => out_time f (result_size p q z k)))
  · exact Nat.zero_le _

def negTime (fee : Num.Q → Nat) (M : Nat) (x : E) :=
  let a := get M x false
  a.2+match a.1 with
    | .error _ => 0
    | .ok z => outTime fee (word M) ⟨-z.n,z.d,!Num.negative z⟩

def scalarTime (fee : Num.Q → Nat) (M : Nat) : E → Nat
  | .ap (.fn _) a =>
    negTime fee M a+match a with
    | .cell none x (.cell none y .nil) => both fee M x y false+both fee M x y true
    | _ => 0
  | _ => 0

def scalarPrice (F M : Nat) :=
  fetchPrice M+outPrice F (word M)+(bothPrice F M+bothPrice F M)

theorem scalar_time {fee F M u} (f : FormatBound fee F) (h : bytes u ≤ M) :
    scalarTime fee M u ≤ scalarPrice F M := by
  unfold scalarTime;split
  · rename_i op a
    rw [Work.apSize] at h
    have z := fetch false (by omega : bytes a ≤ M)
    apply Nat.add_le_add
    · unfold negTime
      apply Nat.add_le_add z.2.1
      split
      · exact Nat.zero_le _
      · rename_i y hy
        apply out_time f
        simpa [limbs,Depth.bits_neg] using z.2.2 _ hy
    · split
      · rename_i x y
        rw [Work.cellSize,Work.cellSize] at h
        exact Nat.add_le_add (pair_time f (by omega) (by omega) _) (pair_time f (by omega) (by omega) _)
      · exact Nat.zero_le _
  · exact Nat.zero_le _

#print axioms scalar_time
end Carry.Bit
