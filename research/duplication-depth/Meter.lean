import Wire
import Integers

namespace Depth

/-- Weight every visited state, including the initial and final ones, by a
    polynomial in the source size and the live tree (including integer bits).
    Degree 0 counts states; degree 1 charges a complete scan per state. -/
inductive Meter (P : Program) (n k : Nat) : E → Nat → Nat → E → Prop where
  | start (u) : Meter P n k u 0 ((n + u.raw + 1)^k) u
  | next : Meter P n k t m w a → Step P a b →
      Meter P n k t (m+1) (w + (n + b.raw + 1)^k) b

theorem Meter.run {P n k u m w v} (h : Meter P n k u m w v) : Run P u m v := by
  induction h with
  | start => exact .start _
  | next _ step ih => exact .next ih step

def polynomial (n d k : Nat) :=
  (budget n d + 1) * (n + 4*budget n d + 1)^k

theorem paid {s d a k m w v} (ok : verify s d a = true)
    (tr : Meter s.program s.size k (s.expr.label []) m w v) :
    w ≤ (m+1)*(s.size+4*budget s.size d+1)^k := by
  induction tr with
  | start =>
    have h := ((verified ok).2 _ _ (.start _)).2.2.2
    simp only [Nat.zero_add,Nat.one_mul]
    exact Nat.pow_le_pow_left (by omega) _
  | @next m w a b prev st ih =>
    have h := ((verified ok).2 _ _ (.next prev.run st)).2.2.2
    rw [Nat.succ_mul (m+1)]
    exact Nat.add_le_add ih (Nat.pow_le_pow_left (by omega) k)

/-- Top-level event, depth, size and cumulative cost theorem. The evidence
    producer is arbitrary. Its code and trustworthiness are immaterial. -/
theorem full_soundness {s d a} (ok : verify s d a = true) :
    Acc (fun y x => Step s.program x y) (s.expr.label []) ∧
    (∀ m v, Run s.program (s.expr.label []) m v →
       Has a.table v a.root ∧ v.depth ≤ d ∧ v.units + m ≤ budget s.size d ∧
       v.raw + 4*m ≤ 4*budget s.size d) ∧
    ∀ k m w v, Meter s.program s.size k (s.expr.label []) m w v →
       w ≤ polynomial s.size d k := by
  obtain ⟨sn,prefixes⟩ := verified ok
  refine ⟨sn,prefixes, fun k m w v h => ?_⟩
  have stepBound := (prefixes m v h.run).2.2.1
  exact Nat.le_trans (paid ok h) (Nat.mul_le_mul_right _ (by omega))
#print axioms full_soundness
end Depth
