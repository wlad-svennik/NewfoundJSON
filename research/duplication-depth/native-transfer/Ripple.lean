import Complete
/- Magnitudes as binary stacks. read = (x % 2,x / 2), push = 2*x+bit.
   Every tick operates on a fixed number of bits. Nat holds the denotation
   of a stack. The executing backend for Nat is separate from this model. -/
namespace Carry.Bit
abbrev Run := Nat × Nat

def add : Nat → Nat → Nat → Nat → Run
  | 0, _, _, c => (c,1)
  | n+1, a,b,c =>
    let t := a%2+b%2+c
    let r := add n (a/2) (b/2) (t/2)
    (2*r.1+t%2,r.2+1)

theorem half {a n} (h : a < 2^(n+1)) : a/2 < 2^n :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.pow_succ] at h;exact h)

theorem add_ok (n a b c) (ha : a < 2^n) (hb : b < 2^n) (hc : c < 2) :
    (add n a b c).1 = a+b+c ∧ (add n a b c).2 = n+1 := by
  induction n generalizing a b c with
  | zero => simp only [Nat.pow_zero] at *;rw [add];dsimp only;constructor <;> omega
  | succ n ih =>
    have h := ih _ _ ((a%2+b%2+c)/2) (half ha) (half hb) (by omega)
    rw [add];dsimp only;constructor <;> omega

structure Diff where
  low : Nat
  borrow : Nat
  time : Nat

def minus : Nat → Nat → Nat → Nat → Diff
  | 0, _, _, c => ⟨0,c,1⟩
  | n+1, a,b,c =>
    let t := 2+a%2-b%2-c
    let r := minus n (a/2) (b/2) (1-t/2)
    ⟨2*r.low+t%2,r.borrow,r.time+1⟩

theorem minus_ok (n a b c) (ha : a < 2^n) (hb : b < 2^n) (hc : c < 2) :
    let r := minus n a b c
    r.low+b+c = a+2^n*r.borrow ∧ r.low < 2^n ∧ r.borrow < 2 ∧ r.time = n+1 := by
  induction n generalizing a b c with
  | zero =>
    simp only [Nat.pow_zero,minus,Nat.one_mul] at *
    exact ⟨by omega,by omega,hc,trivial⟩
  | succ n ih =>
    have h := ih _ _ (1-(2+a%2-b%2-c)/2) (half ha) (half hb) (by omega)
    simp only [minus,Nat.pow_succ,Nat.mul_right_comm (2^n) 2] at *
    omega

def subtract (n a b : Nat) : Nat × Bool × Nat :=
  let s := minus n a b 0
  (if s.borrow = 1 then 0 else s.low,decide (s.borrow = 1),s.time+1)

theorem sub_ok {n a b} (ha : a < 2^n) (hb : b < 2^n) :
    subtract n a b = (a-b,decide (a < b),n+2) := by
  have h := minus_ok n a b 0 ha hb (by decide)
  dsimp only at h
  unfold subtract
  dsimp only
  by_cases e : (minus n a b 0).borrow = 1
  · have q : a < b := by rw [e,Nat.mul_one] at h;omega
    simp [e,q,Nat.sub_eq_zero_of_le (Nat.le_of_lt q),h.2.2.2]
  · have t : (minus n a b 0).borrow = 0 := by omega
    rw [t,Nat.mul_zero] at h
    have q : ¬a < b := by omega
    simp [e,q,h.2.2.2,show (minus n a b 0).low = a-b from by omega]

def times (w a : Nat) : Nat → Nat → Run
  | 0, _ => (0,1)
  | n+1,b =>
    let r := times w a n (b/2)
    let s := add (w+w) (2*r.1) (if b%2 = 1 then a else 0) 0
    (s.1,r.2+s.2+1)

theorem times_ok {w a n b} (ha : a < 2^w) (hb : b < 2^n) (le : n ≤ w) :
    (times w a n b).1 = a*b ∧ (times w a n b).2 = 1+n*(w+w+2) := by
  induction n generalizing b with
  | zero =>
    rw [Nat.pow_zero] at hb
    simp [times,show b=0 by omega]
  | succ n ih =>
    obtain ⟨r,t⟩ := ih (half hb) (by omega)
    have bound := Nat.mul_lt_mul_of_lt_of_lt ha
      (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) le))
    rw [← Nat.pow_add] at bound
    have e : a*b = 2*(a*(b/2))+a*(b%2) := by
      rw [Nat.mul_left_comm 2 a,← Nat.mul_add,Nat.div_add_mod]
    have small := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ w+w))
    rw [times]
    dsimp only
    rw [r,t,Nat.succ_mul n (w+w+2)]
    have q := add_ok (w+w) (2*(a*(b/2))) (if b%2 = 1 then a else 0) 0
      (by omega) (by split <;> omega) (by decide)
    rw [q.1,q.2]
    by_cases f : b%2 = 1
    · rw [if_pos f];rw [f,Nat.mul_one] at e;omega
    · rw [if_neg f];rw [show b%2=0 by omega,Nat.mul_zero] at e;omega
#print axioms times_ok
end Carry.Bit
