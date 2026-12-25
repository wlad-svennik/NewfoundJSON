import ReadWork
namespace Carry.Bit
open Bridge

def signedMul (w : Nat) (x y : Int) : Int × Nat :=
  let r := times w x.natAbs w y.natAbs
  (if decide (x < 0) != decide (y < 0) then -(r.1:Int) else ↑r.1,r.2+2)

theorem mul_ok {x y w} (h : Depth.bits x ≤ w) (g : Depth.bits y ≤ w) :
    signedMul w x y = (x*y,1+w*(w+w+2)+2) := by
  have t := times_ok
    (Nat.lt_of_lt_of_le (Depth.bits_fit x) (Nat.pow_le_pow_right (by decide) h))
    (Nat.lt_of_lt_of_le (Depth.bits_fit y) (Nat.pow_le_pow_right (by decide) g))
    (Nat.le_refl _)
  simp only [signedMul,t.1,t.2,Int.natCast_mul]
  have a : (x.natAbs : Int) = if x < 0 then -x else x := by split <;> omega
  have b : (y.natAbs : Int) = if y < 0 then -y else y := by split <;> omega
  rw [a,b]
  by_cases p : x < 0 <;> by_cases q : y < 0 <;> simp [p,q,Int.neg_mul,Int.mul_neg]

def signedAdd (w : Nat) (x y : Int) : Int × Nat :=
  let a := add w x.natAbs y.natAbs 0
  let l := subtract w x.natAbs y.natAbs
  let r := subtract w y.natAbs x.natAbs
  let z : Int := if x < 0 then
      if y < 0 then -a.1 else if l.2.1 then ↑r.1 else -l.1
    else if y < 0 then if l.2.1 then -r.1 else ↑l.1 else ↑a.1
  (z,a.2+l.2.2+r.2.2+4)

theorem sum_ok {x y w} (h : Depth.bits x ≤ w) (g : Depth.bits y ≤ w) :
    signedAdd w x y = (x+y,(w+1)+(w+2)+(w+2)+4) := by
  have a := Nat.lt_of_lt_of_le (Depth.bits_fit x) (Nat.pow_le_pow_right (by decide) h)
  have b := Nat.lt_of_lt_of_le (Depth.bits_fit y) (Nat.pow_le_pow_right (by decide) g)
  have u := add_ok w _ _ 0 a b (by decide)
  simp only [signedAdd,u.1,u.2,sub_ok a b,sub_ok b a,decide_eq_true_eq]
  congr 1
  repeat' first | omega | split

def readNumber (M : Nat) : E → Except String Num.Q × Nat
  | .lit "float" s => parseFloat M s
  | .lit "int" s =>
    let a := readInt M s
    (match a.1 with | none => .error "bad integer" | some n => .ok {n},a.2)
  | _ => (.error "expected a number",1)

def readPrice (M : Nat) := parsePrice M+intPrice M+M+2
theorem number_ok {x M} (size : bytes x ≤ M) :
    (readNumber M x).1 = Num.number x ∧ (readNumber M x).2 ≤ readPrice M := by
  unfold readNumber
  split
  · rename_i s
    simp only [bytes,content] at size
    have t := parse_ok (s:=s) (M:=M) (by omega)
    exact ⟨t.1,Nat.le_trans t.2 (by unfold readPrice;omega)⟩
  · rename_i s
    simp only [bytes,content] at size
    have t := readInt_ok (s:=s) (M:=M) (by omega)
    dsimp only
    rw [t.1,Num.number]
    exact ⟨by cases s.toInt? <;> rfl,Nat.le_trans t.2 (by unfold readPrice;omega)⟩
  · rename_i _ a b
    rw [Num.number.eq_3 x a b]
    exact ⟨rfl,by dsimp only;unfold readPrice;omega⟩
#print axioms mul_ok
#print axioms sum_ok
#print axioms number_ok
end Carry.Bit
