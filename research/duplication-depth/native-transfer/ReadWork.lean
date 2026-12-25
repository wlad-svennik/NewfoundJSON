import FloatWork
namespace Carry.Bit

def digitsIn (w : Nat) (s : String) (j i : String.Pos) (a : Nat) : Run :=
  if h : i < j then
    let u := digitIn w a ((s.get i).toNat-48)
    let t := digitsIn w s j (s.next i) u.1
    (t.1,t.2+u.2+1)
  else (a,1)
termination_by j.byteIdx-i.byteIdx
decreasing_by change i.byteIdx < j.byteIdx at h;have := String.lt_next s i;omega

theorem digits_ok {s : String} {i j : String.Pos} (a b M : Nat)
    (all : String.anyAux s j (fun c => !c.isDigit) i = false)
    (lt : a < 10^b) (le : b+(j.byteIdx-i.byteIdx) ≤ M) :
    (digitsIn (window M) s j i a).1 =
      String.foldlAux (fun n c => n*10+(c.toNat-'0'.toNat)) s j i a ∧
    (digitsIn (window M) s j i a).2 ≤ (digitPrice (window M)+1)*(j.byteIdx-i.byteIdx)+1 := by
  rw [digitsIn,String.foldlAux.eq_1]
  split
  · rename_i h
    rw [String.anyAux.eq_1,dif_pos h] at all
    split at all
    · contradiction
    rename_i hc
    have d : (s.get i).toNat - 48 < 10 := by
      have t : (s.get i).val ≤ 57 := by simp [Char.isDigit] at hc;exact hc.2
      have e : (s.get i).toNat ≤ 57 := t;omega
    have k := String.lt_next s i
    change i.byteIdx < j.byteIdx at h
    have r := read_ok (w:=window M) (by unfold window;omega)
      (Nat.lt_trans lt (ten_bits (by unfold window;omega))) d
    rw [r];dsimp only
    obtain ⟨a',b'⟩ := digits_ok (a*10+((s.get i).toNat-48)) (b+1) M all
      (by rw [Nat.pow_succ];omega) (by omega)
    have z := Nat.mul_le_mul_left (digitPrice (window M)+1)
      (by omega : j.byteIdx-(s.next i).byteIdx+1 ≤ j.byteIdx-i.byteIdx)
    rw [Nat.mul_succ] at z
    refine ⟨a',?_⟩
    unfold digitPrice at *;omega
  · exact ⟨rfl,by dsimp only;omega⟩
termination_by j.byteIdx-i.byteIdx
decreasing_by have := String.lt_next s i;omega

def magnitude (M : Nat) (t : Substring) : Option Nat × Nat :=
  if t.isNat then
    let a := digitsIn (window M) t.str t.stopPos t.startPos 0
    (some a.1,a.2)
  else (none,1)

def intPrice (M : Nat) := (digitPrice (window M)+1)*M+1
theorem magnitude_ok {t : Substring} {M}
    (h : t.stopPos.byteIdx - t.startPos.byteIdx ≤ M) :
    (magnitude M t).1 = t.toNat? ∧ (magnitude M t).2 ≤ intPrice M := by
  unfold magnitude Substring.toNat?
  split
  · rename_i ht
    have v : String.anyAux t.str t.stopPos (fun c => !c.isDigit) t.startPos = false := by
      simpa [Substring.isNat,Substring.all,Substring.any] using ht
    have z := digits_ok 0 0 M v (by decide) (by omega)
    exact ⟨congrArg some z.1,Nat.le_trans z.2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)⟩
  · exact ⟨rfl,by unfold intPrice;dsimp only;omega⟩

def readInt (M : Nat) (s : String) : Option Int × Nat :=
  if s.get 0 = '-' then
    let v := magnitude M (s.toSubstring.drop 1)
    (v.1.map (fun n => -Int.ofNat n),v.2+M+2)
  else if s.isNat then
    let v := digitsIn (window M) s s.endPos 0 0
    (some (Int.ofNat v.1),v.2+M+2)
  else (none,M+2)

theorem readInt_ok {M} {s : String} (h : s.utf8ByteSize ≤ M) :
    (readInt M s).1 = s.toInt? ∧ (readInt M s).2 ≤ intPrice M+M+2 := by
  unfold readInt String.toInt?
  split
  · have r := magnitude_ok (M:=M) (t:=s.toSubstring.drop 1) (by
      simp only [Substring.drop,Substring.nextn,Substring.next,String.toSubstring]
      split <;> change s.utf8ByteSize - _ ≤ M <;> omega)
    dsimp only
    rw [r.1]
    exact ⟨by cases (s.toSubstring.drop 1).toNat? <;> rfl,by have := r.2;omega⟩
  unfold String.toNat?
  split
  · rename_i ok
    have v : String.anyAux s s.endPos (fun c => !c.isDigit) 0 = false := by
      simpa [String.all,String.any] using (Bool.and_eq_true_iff.mp ok).2
    have z := digits_ok 0 0 M v (by decide) (by change 0+(s.utf8ByteSize-0) ≤ M;omega)
    have b := Nat.le_trans z.2 (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (by change s.utf8ByteSize-0 ≤ M;omega : s.endPos.byteIdx-(0:String.Pos).byteIdx ≤ M)) _)
    exact ⟨congrArg (fun a => some (Int.ofNat a)) z.1, Nat.add_le_add_right (Nat.add_le_add_right b _) _⟩
  · exact ⟨rfl,by dsimp only;omega⟩
#print axioms readInt_ok
end Carry.Bit
