import Rounding
namespace Carry.Bit
open Bridge

theorem ten_bits {i w : Nat} (h : 4*i+1 ≤ w) : 10^i < 2^w := by
  have a := Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) i
  rw [← Nat.pow_mul] at a
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [Nat.pow_succ] at b
  have := Nat.pow_pos (by decide : 0 < 2) (n:=4*i)
  omega

def window (M : Nat) := 2000+4*M
def digitPrice (w : Nat) := 1+4*(w+w+2)+(w+w+1)+1
def decimalPrice (w : Nat) := 1+w*(2+4*(w+w+2))
def scalePrice (w : Nat) :=
  decimalPrice w+decimalPrice w+(1+w*(w+w+2))+roundPrice (4*w+1100)
def parsePrice (M : Nat) :=
  M*(digitPrice (window M)+10*(window M+1))+20*(window M+1)+scalePrice (window M)

/-- A prefix's significand and exponent support the single-digit
    operation on stacks of the chosen width, even on a later failure. -/
theorem prefix_digits {r i M d a} (h : small i r) (le : i ≤ M)
    (key : a = r.1 ∨ a = r.2.2.1) (dig : d < 10) :
    digitIn (window M) a d = (a*10+d,digitPrice (window M)) := by
  have b : a < 10^i := by rcases key with rfl|rfl;exact h.1;exact h.2.1
  exact read_ok (by unfold window;omega)
    (Nat.lt_trans b (ten_bits (by unfold window;omega))) dig

def scaleRound (w a : Nat) (k : Int) (minus : Bool) : Except String Num.Q × Nat :=
  let left := powTen w k.toNat
  let right := powTen w (-k).toNat
  let m := times w a w left.1
  let v := binary (4*w+1100) ⟨if minus then -(m.1:Int) else ↑m.1,right.1,false⟩
  (v.1,left.2+right.2+m.2+v.2)

theorem scale_ok {w a k} (minus : Bool) (hw : 4 ≤ w)
    (ha : a < 2^w) (lo : 4*((-k : Int).toNat+1) ≤ w) (hi : 4*((k:Int).toNat+1) ≤ w) :
    (scaleRound w a k minus).1 =
      Num.binary ⟨if minus then -(Num.scale10 a k).n else (Num.scale10 a k).n,
                   (Num.scale10 a k).d,false⟩ ∧
    (scaleRound w a k minus).2 ≤ scalePrice w := by
  have l := ten_bits (by omega : 4*k.toNat+1 ≤ w)
  have r := ten_bits (by omega : 4*(-k).toNat+1 ≤ w)
  have ht := times_ok ha l (Nat.le_refl _)
  let x : Num.Q := ⟨if minus then -((a*10^k.toNat : Nat):Int) else ↑(a*10^k.toNat : Nat),
                      10^(-k).toNat,false⟩
  have u : 2*limbs x+1100 ≤ 4*w+1100 := by
    have z := Nat.mul_lt_mul_of_lt_of_lt ha l
    rw [←Nat.pow_add] at z
    have hx : Depth.bits x.n ≤ w+w := by
      apply Depth.bits_min (by omega)
      simp only [x];split <;> simp only [Int.natAbs_neg,Int.natAbs_ofNat] <;> exact z
    have hd : Depth.bits x.d ≤ w := Depth.bits_min (by omega) (by rw [Int.natAbs_ofNat];exact r)
    unfold limbs;omega
  have ok := binary_ok u
  have e : 1+k.toNat*(2+4*(w+w+2)) ≤ decimalPrice w :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have f : 1+(-k).toNat*(2+4*(w+w+2)) ≤ decimalPrice w :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  simp only [scaleRound,powTen_ok hi,powTen_ok lo,ht.1,ht.2,scalePrice]
  exact ⟨by simpa [x,Num.scale10,Int.natCast_pow] using ok.1,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add e f) _) ok.2⟩

def afterDigits (w : Nat) (s : String) (r : State) : Except String Num.Q × Nat :=
  let k := expo r
  let neg := r.2.2.2.2.2.2
  if r.1 == 0 || k < -(s.length : Int)-325 then (.ok ⟨0,1,neg⟩,0)
  else if k > 309 then (.error "number out of range",0)
  else scaleRound w r.1 k neg

def parseFloat (M : Nat) (s : String) : Except String Num.Q × Nat :=
  let w := window M
  let r := parseLoop init s.toList
  let t := r.2*(digitPrice w+10*(w+1))+20*(w+1)
  match r.1 with
  | .error msg => (.error msg,t)
  | .ok u => let v := afterDigits w s u; (v.1,t+v.2)

theorem parse_ok {s M} (size : String.utf8ByteSize s ≤ M) :
    (parseFloat M s).1 = Num.parse s ∧ (parseFloat M s).2 ≤ parsePrice M := by
  have t := loop_ok (i:=0) (r:=init) s.toList (by unfold small init;decide)
  have c : (parseLoop init s.toList).2 ≤ M :=
    Nat.le_trans t.2.1 (Nat.le_trans (chars s) size)
  have bill := Nat.add_le_add_right (Nat.mul_le_mul_right (digitPrice (window M)+10*(window M+1)) c)
    (20*(window M+1))
  rw [parse_eq,←t.1]
  unfold parseFloat parsePrice
  dsimp only
  cases ht : (parseLoop init s.toList).1 with
  | error => exact ⟨rfl,Nat.le_trans bill (Nat.le_add_right _ _)⟩
  | ok r =>
    simp only [bind,Except.bind,afterDigits,finish]
    split
    · exact ⟨rfl,Nat.add_le_add bill (Nat.zero_le _)⟩
    split
    · exact ⟨rfl,Nat.add_le_add bill (Nat.zero_le _)⟩
    rename_i lo hi
    obtain ⟨a,b,d⟩ := scaling ht lo hi
    have aux := scale_ok (w:=window M) (k:=expo r) r.2.2.2.2.2.2 (by unfold window;omega)
      (Nat.lt_trans a (ten_bits (by unfold window;omega)))
      (by unfold window;omega) (by unfold window;omega)
    exact ⟨aux.1,Nat.add_le_add bill aux.2⟩
#print axioms parse_ok
end Carry.Bit
