import Named

namespace Depth

theorem uses_bound (e : Expr) : e.uses.length ≤ e.size := by
  induction e <;> simp only [Expr.uses, Expr.size, List.length_append, List.length_cons,
    List.length_nil] <;> try omega
  case lam i p b ih =>
    have : (minusNames b.uses p).length ≤ b.uses.length := List.length_filter_le _ _
    omega

theorem bind_size (p : Pattern) (u : Uses) :
    (p.bind u).raw ≤ p.size * (1+u.length) := by
  induction p <;> simp only [Pattern.size,Pattern.bind,Pat.raw,List.length_map,
    Nat.add_mul, Nat.one_mul] <;> try omega
  case name x =>
    have := List.length_filter_le (fun v : String × Nat => v.1 == x) u
    omega

theorem capture_size (u : Uses) : (captures u).raw = 1+2*u.length := by
  induction u <;> simp only [captures,E.raw,List.length_nil,List.length_cons] <;> omega

def extras (xs : List (Nat × Code)) :=
  (xs.map (fun p => p.2.body.raw + p.2.pat.raw)).sum

theorem extras_append (xs ys) : extras (xs ++ ys) = extras xs + extras ys := by
  simp [extras,Duplication.sum_append]

def mass (e : Expr) := e.skeleton.raw + extras e.functions

theorem mass_bound (e : Expr) : mass e ≤ 4*(e.size * e.size) := by
  induction e with
  | lam i p b ih =>
    have u := uses_bound b
    have v : (minusNames b.uses p).length ≤ b.uses.length := List.length_filter_le _ _
    have z := Nat.le_trans (bind_size p b.uses)
      (Nat.mul_le_mul_left p.size (show 1+b.uses.length ≤ 1+b.size by omega))
    have cons : ∀ (k : Nat) (c : Code) l, extras ((k,c)::l) =
        c.body.raw + c.pat.raw + extras l := by intros; simp [extras]
    simp only [mass,Expr.skeleton,E.raw,Expr.functions,capture_size,cons,
      Expr.size,Nat.add_mul, Nat.mul_add, Nat.one_mul,Nat.mul_one] at ih z ⊢
    omega
  | app _ _ _ ia ib | arith _ _ _ ia ib | cell _ _ _ ia ib =>
    simp only [mass,Expr.skeleton,E.raw,Expr.functions,extras_append,Expr.size,
      Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at ia ib ⊢
    omega
  | array _ _ _ ih | obj _ _ ih =>
    simp only [mass,Expr.skeleton,E.raw,Expr.functions,Expr.size,
      Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at ih ⊢
    omega
  | _ => simp [mass,extras,Expr.skeleton,E.raw,Expr.functions,Expr.size,
          Nat.add_mul,Nat.mul_add] <;> omega

def envelope (n : Nat) := 4*(n*n)+2

theorem lower_bound (e : Expr) : e.lower.size ≤ envelope e.size :=
  Nat.add_le_add_right (mass_bound e) 2

theorem budget_mono {m n : Nat} (h : m ≤ n) (d) : budget m d ≤ budget n d :=
  Nat.mul_le_mul h (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) d))

theorem poly_mono {m n : Nat} (h : m ≤ n) (d k) :
    polynomial m d k ≤ polynomial n d k := by
  have := budget_mono h d
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k)

/-- No preconditions on the proposal table, the named program, or its
    execution. Polynomial in the named AST and its literal bit sizes. -/
theorem check_sound {e d ev} (ok : check e d ev = true) :
    Acc (fun y x => Step e.lower.program x y) (e.skeleton.label []) ∧
    (∀ m v, Run e.lower.program (e.skeleton.label []) m v →
      Has ev.table v ev.root ∧ v.depth ≤ d ∧
      v.units + m ≤ budget (envelope e.size) d ∧
      v.raw + 4*m ≤ 4*budget (envelope e.size) d) ∧
    ∀ k m w v, Meter e.lower.program e.lower.size k (e.skeleton.label []) m w v →
      w ≤ polynomial (envelope e.size) d k := by
  obtain ⟨acc,all,paid⟩ := full_soundness (extract ok)
  refine ⟨acc, fun m v r => ?_, fun k m w v r =>
    Nat.le_trans (paid k m w v r) (poly_mono (lower_bound e) d k)⟩
  obtain ⟨g,h,t,b⟩ := all m v r
  have := budget_mono (lower_bound e) d
  exact ⟨g,h,by omega,by omega⟩
#print axioms check_sound
end Depth
