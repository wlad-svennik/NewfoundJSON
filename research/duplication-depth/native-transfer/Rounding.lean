import DigitsWork
namespace Carry.Bit
open Bridge

/-- Long division returns both quotient and remainder. The zero case
    matches Nat's total division convention. -/
def quotient (w a d : Nat) : QR :=
  if d = 0 then ⟨0,a,w+1⟩ else divide w d w a

theorem quotient_ok {w a d} (ha : a < 2^w) (hd : d < 2^w) :
    let q := quotient w a d
    q.q = a/d ∧ q.r = a%d ∧ q.time ≤ w+1+w*(w+4) := by
  unfold quotient
  split
  · subst d;simp
  · rename_i ne
    have := divide_ok hd (by omega) ha
    dsimp only at *
    exact ⟨this.1,this.2.1,by omega⟩

def round (w a d : Nat) : Run :=
  let q := quotient w a d
  let r := q.r*2
  let s := if r > d || (r == d && q.q%2 == 1) then q.q+1 else q.q
  (s,q.time+4*(w+2))

theorem round_ok {w a d} (ha : a < 2^w) (hd : d < 2^w) :
    (round w a d).1 = Num.roundEven a d ∧ (round w a d).2 ≤ w+1+w*(w+4)+4*(w+2) := by
  have h := quotient_ok ha hd
  dsimp only at h
  simp only [round,Num.roundEven,h.1,h.2.1]
  exact ⟨trivial,Nat.add_le_add_right h.2.2 _⟩

theorem shift_fit {a n t w} (h : a < 2^n) (e : n+t ≤ w) : a <<< t < 2^w := by
  rw [Nat.shiftLeft_eq]
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) e)
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))

def roundPrice (w : Nat) := w+1+w*(w+4)+4*(w+2)+40*(w+2)

/-- Two comparisons of exponents, normalising shifts, division, test for
    ties, overflow checks and recomposition. All shifts use the stack model. -/
def binary (w : Nat) (x : Num.Q) : Except String Num.Q × Nat :=
  let a := x.n.natAbs
  let k := (a.log2 : Int) - x.d.log2
  if a == 0 then (.ok {n := 0, negZero := Num.negative x},w+1)
  else if k > 1024 then (.error "number out of range",4*(w+1))
  else
    let u := push a (-k).toNat
    let v := push x.d k.toNat
    let e := max (-1074) ((if u.1 < v.1 then k-1 else k)-52)
    let s := push a (-e).toNat
    let t := push x.d e.toNat
    let r := round w s.1 t.1
    let m := r.1
    let z := push m e.toNat
    let den := push 1 (-e).toNat
    let time := 24*(w+2)+u.2+v.2+s.2+t.2+r.2+z.2+den.2
    if e > 971 || (e == 971 && m >= 2^53) then (.error "number out of range",time)
    else (.ok ⟨if x.n < 0 then -(z.1:Int) else ↑z.1,den.1,m == 0 && x.n < 0⟩,time)

theorem binary_ok {x w} (h : 2*limbs x + 1100 ≤ w) :
    (binary w x).1 = Num.binary x ∧ (binary w x).2 ≤ roundPrice w := by
  have ha : limb x.n.natAbs ≤ limbs x := Nat.le_max_left _ _
  have hd : limb x.d ≤ limbs x := Nat.le_max_right _ _
  let k := (x.n.natAbs.log2 : Int)-x.d.log2
  let e := max (-1074) ((if (x.n.natAbs <<< (-k).toNat) < (x.d <<< k.toNat)
      then k-1 else k)-52)
  have c : k.natAbs ≤ limbs x := by unfold k;unfold limb at ha hd;omega
  by_cases hi : k > 1024
  · unfold k at hi; simp only [binary,Num.binary,k,bind,Except.bind,pure,Except.pure,hi,if_true]
    split <;> simp only [roundPrice] <;> constructor <;> first | rfl | trivial | omega
  have lo : -1074 ≤ e := Int.le_max_left _ _
  have up : e ≤ 972 := by unfold e;split <;> omega
  have rm := round_ok
    (shift_fit (fit x.n.natAbs) (by omega : limb x.n.natAbs+(-e).toNat ≤ w))
    (shift_fit (fit x.d) (by omega : limb x.d+e.toNat ≤ w))
  simp only [binary,Num.binary,bind,Except.bind,pure,Except.pure,push_ok]
  unfold e k at rm
  unfold k at hi
  simp only [hi,if_false,rm.1]
  split
  · exact ⟨rfl,by unfold roundPrice;dsimp only;omega⟩
  simp only [apply_ite Prod.fst,apply_ite Prod.snd,ite_self,true_and,roundPrice]
  unfold e k at lo up
  unfold k at c
  omega
#print axioms binary_ok
end Carry.Bit
