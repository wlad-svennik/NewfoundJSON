import Size
namespace Depth

/-- Contract of the certificate-producing checker. For any fixed source,
    the generator is allowed to fail or propose arbitrary incorrect facts.
    Its output contributes no proof hypothesis. -/
def certified (propose : Expr → Nat → Option Evidence) (e : Expr) (d : Nat) : Bool :=
  match propose e d with
  | none => false
  | some ev => check e d ev

/-- Public statement without reference to any particular table, history
    algorithm, evaluation strategy or successful-evaluation assumption. -/
def Safe (e : Expr) (d : Nat) : Prop :=
  Acc (fun y x => Step e.lower.program x y) (e.skeleton.label []) ∧
  (∀ m v, Run e.lower.program (e.skeleton.label []) m v →
    v.depth ≤ d ∧ v.units + m ≤ budget (envelope e.size) d ∧
      v.raw + 4*m ≤ 4*budget (envelope e.size) d) ∧
  ∀ k m w v, Meter e.lower.program e.lower.size k (e.skeleton.label []) m w v →
    w ≤ polynomial (envelope e.size) d k

theorem safe_of_check {e d ev} (ok : check e d ev = true) : Safe e d := by
  obtain ⟨sn,steps,work⟩ := check_sound ok
  exact ⟨sn, fun m v h => (steps m v h).2, work⟩

theorem certified_sound (propose : Expr → Nat → Option Evidence) {e d}
    (ok : certified propose e d = true) : Safe e d := by
  unfold certified at ok
  split at ok
  · contradiction
  · exact safe_of_check ok

theorem no_infinite_run {e d} (h : Safe e d) :
    ¬ ∃ r : Nat → E, r 0 = e.skeleton.label [] ∧ ∀ i, Step e.lower.program (r i) (r (i+1)) := by
  rintro ⟨r, r0, next⟩
  have runs : ∀ i, Run e.lower.program (e.skeleton.label []) i (r i) := by
    intro i
    induction i with
    | zero => rw [r0]; exact .start _
    | succ k ih => exact .next ih (next k)
  have := (h.2.1 _ _ (runs (budget (envelope e.size) d + 1))).2.1
  omega

#print axioms certified_sound
#print axioms no_infinite_run
end Depth
