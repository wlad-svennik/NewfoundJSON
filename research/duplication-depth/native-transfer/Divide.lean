import Ripple
namespace Carry.Bit
structure QR where
  q : Nat
  r : Nat
  time : Nat

def divide (w d : Nat) : Nat → Nat → QR
  | 0, _ => ⟨0,0,1⟩
  | n+1, a =>
    let p := divide w d n (a/2)
    let next := 2*p.r+a%2
    let t := subtract (w+1) next d
    if t.2.1 then ⟨2*p.q,next,p.time+t.2.2+1⟩
    else ⟨2*p.q+1,t.1,p.time+t.2.2+1⟩

theorem inv {w d n a} (hd : d < 2^w) (pos : 0 < d) (ha : a < 2^n) :
    let p := divide w d n a
    p.q*d+p.r = a ∧ p.r < d ∧ p.time = 1+n*(w+4) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.pow_zero] at ha
    simp [divide,pos,show a=0 by omega]
  | succ n ih =>
    let p := divide w d n (a/2)
    have t : p.q*d+p.r=a/2 ∧ p.r<d ∧ p.time=1+n*(w+4) := ih (half ha)
    have s := sub_ok (n:=w+1) (a:=2*p.r+a%2) (b:=d)
      (by rw [Nat.pow_succ];omega) (by rw [Nat.pow_succ];omega)
    unfold p at *
    rw [divide]
    dsimp only
    rw [s,Nat.succ_mul n (w+4)]
    dsimp only
    split <;> rename_i h
    · simp only [decide_eq_true_eq] at h
      simp only [Nat.mul_assoc];omega
    · simp only [decide_eq_true_eq] at h
      simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc];omega

theorem divide_ok {w d n a} (hd : d < 2^w) (pos : 0 < d) (ha : a < 2^n) :
    let p := divide w d n a
    p.q = a/d ∧ p.r = a%d ∧ p.time = 1+n*(w+4) := by
  let p := divide w d n a
  have h : p.q*d+p.r=a ∧ p.r<d ∧ p.time=1+n*(w+4) := inv hd pos ha
  have q : a/d = p.q := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul];omega)
  refine ⟨q.symm,?_,h.2.2⟩
  unfold p at *
  rw [Nat.mod_eq_sub_mul_div,q,Nat.mul_comm d];omega

/-- The two shifts used in binary rounding insert a zero or discard a bit. -/
def push (a : Nat) : Nat → Run
  | 0 => (a,1)
  | n+1 => let r := push a n; (2*r.1,r.2+1)

theorem push_ok (a n) : push a n = (a <<< n,n+1) := by
  induction n with
  | zero => simp [push]
  | succ n ih => simp [push,ih,Nat.shiftLeft_eq,Nat.pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

def powTen (w : Nat) : Nat → Run
  | 0 => (1,1)
  | n+1 =>
    let t := powTen w n
    let u := times w t.1 4 10
    (u.1,t.2+u.2+1)

theorem powTen_ok {w n} (h : 4*(n+1) ≤ w) :
    powTen w n = (10^n,1+n*(2+4*(w+w+2))) := by
  induction n with
  | zero => simp [powTen]
  | succ n ih =>
    have lim : 10^n < 2^w := by
      have z := Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) n
      rw [← Nat.pow_mul] at z
      have v := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*n+1 ≤ w)
      rw [Nat.pow_succ] at v
      have := Nat.pow_pos (by decide : 0 < 2) (n:=4*n);omega
    rw [powTen,ih (by omega)]
    dsimp only
    have t := times_ok lim (by decide : 10 < 2^4) (by omega)
    rw [t.1,t.2,Nat.pow_succ,Nat.succ_mul n]
    congr 1;omega
#print axioms divide_ok
#print axioms powTen_ok
end Carry.Bit
