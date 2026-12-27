/- Alternative dynamic guard for the doubling example only.
   Track flat list lengths, with none for overflow. The seed [0] needs
   one slot. Each append checks its full length before allocation.
   Both folds use the same budget B fixed by the original input. -/
import Shift

namespace Hierarchy.Cap
open Bridge Witness

def stage (B : Nat) : Nat → Option Nat
  | 0 => if 1 ≤ B then some 1 else none
  | m+1 => (stage B m).bind fun k =>
      if k+k ≤ B then some (k+k) else none

def two (B m : Nat) := (stage B m).bind (stage B)

theorem one_exact (B m : Nat) :
    stage B m = if 2^m ≤ B then some (2^m) else none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stage,ih,Nat.pow_succ,Nat.mul_two]
    by_cases h : 2^m ≤ B
    · rw [if_pos h,Option.some_bind]
    · rw [if_neg h,if_neg (show ¬ 2^m + 2^m ≤ B by omega)]
      rfl

theorem two_exact (B m : Nat) :
    two B m = if 2^(2^m) ≤ B then some (2^(2^m)) else none := by
  rw [two,one_exact]
  by_cases h : 2^m ≤ B
  · rw [if_pos h,Option.some_bind,one_exact]
  · have l : 2^m < 2^(2^m) := Nat.lt_two_pow_self
    rw [if_neg h,if_neg (show ¬ 2^(2^m) ≤ B by omega)]
    rfl

theorem success (B m : Nat) :
    ((stage B m).isSome = true ↔ 2^m ≤ B) ∧
    ((two B m).isSome = true ↔ 2^(2^m) ≤ B) := by
  rw [one_exact,two_exact]
  constructor <;> split <;> simp_all

/-- Even the first stage eventually fails on flat inputs of zeros. -/
theorem eventually_fails {p} (hp : Poly p) :
    ∃ N, ∀ m ≥ N, let B := p (sz (arr (sample m)))
      stage B m = none ∧ two B m = none := by
  obtain ⟨N,b⟩ := eventually_separates
    (hp.sub (.add (.mul .input (.const (sz z + 1))) (.const 1))) 0
  refine ⟨N,fun m hm => ?_⟩
  have h : p (sz (arr (sample m))) < 2^m := by rw [sample_size]; exact b m hm
  have f := (one_exact _ m).trans (if_neg (Nat.not_le_of_gt h))
  exact ⟨f, by rw [two,f]; rfl⟩

#print axioms success
#print axioms eventually_fails
end Hierarchy.Cap
