/-
  Accounting for duplication in NewfoundJSON. Lean 4.19.0, no Mathlib.
  Original abstract unit calculation. The full checked semantics uses its
  weights directly in Model.lean rather than assuming a resource trace.
-/
import Std

namespace Duplication

def weight (n d i : Nat) : Nat := (2*n+1)^(d-i)

def potential (n d : Nat) (s : List Nat) : Nat :=
  (s.map (weight n d)).sum

theorem positive (n d i : Nat) : 1 ≤ weight n d i :=
  Nat.pow_pos (by omega : 0 < 2*n+1)

theorem antitone {i j : Nat} (h : i ≤ j) (n d : Nat) :
    weight n d j ≤ weight n d i :=
  Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left h d)

theorem fork_paid {n d i k : Nat} (hi : i < d) (hk : k ≤ n) :
    k * weight n d (i+1) + k ≤ weight n d i := by
  have one := positive n d (i+1)
  have step : weight n d i = (2*n+1) * weight n d (i+1) := by
    unfold weight
    rw [show d-i = d-(i+1)+1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [step]
  have h₁ := Nat.mul_le_mul_left k one
  have h₂ := Nat.mul_le_mul_right (weight n d (i+1)) (show k+k ≤ 2*n+1 by omega)
  rw [Nat.add_mul] at h₂
  omega

/-- The last index counts dropped units and freshly produced copy units.
    Relocating a unit or increasing its depth for free cannot buy more work. -/
inductive Trace (n d : Nat) : List Nat → List Nat → Nat → Prop where
  | perm {s t} (h : s.Perm t) : Trace n d s t 0
  | raise {i j} (h : i ≤ j) : Trace n d [i] [j] 0
  | drop (i : Nat) : Trace n d [i] [] 1
  | fork {i k} (hi : i < d) (hk : k ≤ n) :
      Trace n d [i] (List.replicate k (i+1)) k
  | parallel {s t u v p q} (a : Trace n d s t p) (b : Trace n d u v q) :
      Trace n d (s ++ u) (t ++ v) (p+q)
  | seq {s t u p q} (a : Trace n d s t p) (b : Trace n d t u q) :
      Trace n d s u (p+q)

theorem replicate_potential (n d i k : Nat) :
    potential n d (List.replicate k i) = k * weight n d i := by
  induction k with
  | zero => simp [potential]
  | succ k ih =>
    simp only [List.replicate_succ, potential, List.map_cons, List.sum_cons,
      Nat.succ_mul] at ih ⊢
    omega

theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem perm_sum {s t : List Nat} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem account {n d s t work} (tr : Trace n d s t work) :
    potential n d t + work ≤ potential n d s := by
  induction tr with
  | perm h =>
    unfold potential
    rw [perm_sum (h.map (weight n d))]
    exact Nat.le_refl _
  | raise h => simpa [potential] using antitone h n d
  | drop i => simpa [potential] using positive n d i
  | fork hi hk =>
    rw [replicate_potential]
    simpa [potential] using fork_paid hi hk
  | parallel _ _ h₁ h₂ =>
    simp only [potential, List.map_append, sum_append] at h₁ h₂ ⊢
    omega
  | seq _ _ h₁ h₂ => omega

theorem size_le (n d : Nat) (s : List Nat) : s.length ≤ potential n d s := by
  induction s with
  | nil => simp
  | cons i tail ih =>
    have h := positive n d i
    simp only [List.length_cons, potential, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Every prefix from m initially unmarked units has bounded live mass plus work. -/
theorem bound {n d m t work} (tr : Trace n d (List.replicate m 0) t work) :
    t.length + work ≤ m * (2*n+1)^d := by
  have h := Nat.le_trans (Nat.add_le_add_right (size_le n d t) work) (account tr)
  rw [replicate_potential] at h
  simpa [weight] using h

#print axioms bound
end Duplication
