import Main
import DepthSize
namespace Carry
open Bridge
def digits (s : String) := if s.get 0 = '-' then s.utf8ByteSize - 1 else s.utf8ByteSize
theorem digitLe (s : String) : digits s ≤ s.utf8ByteSize := by unfold digits;split <;> omega
theorem byteLe (s : String) : s.utf8ByteSize ≤ digits s+1 := by unfold digits;split <;> omega

theorem parseDigits {s : String} {i j : String.Pos} (a b : Nat)
    (all : String.anyAux s j (fun c => !c.isDigit) i = false)
    (lt : a < 10^b) :
    String.foldlAux (fun n c => n*10+(c.toNat-'0'.toNat)) s j i a <
      10^(b+(j.byteIdx-i.byteIdx)) := by
  rw [String.foldlAux.eq_1]
  split
  · rename_i h
    rw [String.anyAux.eq_1,dif_pos h] at all
    split at all
    · contradiction
    rename_i hc
    have d : (s.get i).toNat - '0'.toNat < 10 := by
      have : (s.get i).val ≤ 57 := by
        simp [Char.isDigit] at hc
        exact hc.2
      have e : (s.get i).toNat ≤ 57 := this
      change (s.get i).toNat - 48 < 10;omega
    have k := String.lt_next s i
    change i.byteIdx < j.byteIdx at h
    refine Nat.lt_of_lt_of_le (parseDigits _ (b+1) all ?_) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_succ];omega
  · exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
termination_by j.byteIdx - i.byteIdx
decreasing_by have := String.lt_next s i;omega

theorem parseInt {s : String} {a : Int} (h : s.toInt? = some a) :
    a.natAbs < 10^digits s := by
  unfold String.toInt? digits at *
  split at h
  · rename_i e
    rw [if_pos e]
    generalize ht : s.toSubstring.drop 1 = t at h
    unfold Substring.toNat? at h
    split at h
    · rename_i ok
      cases h
      have e' : t.stopPos.byteIdx - t.startPos.byteIdx ≤ s.utf8ByteSize - 1 := by
        subst t
        simp only [Substring.drop,Substring.nextn,Substring.next,String.toSubstring]
        split
        · rename_i h
          have : 0 = s.utf8ByteSize := congrArg String.Pos.byteIdx h
          rw [←h];simp
        · have := String.lt_next s 0
          change s.utf8ByteSize - (0+((s.next 0).byteIdx - 0)) ≤ _
          change 0 < (s.next 0).byteIdx at this
          omega
      obtain ⟨s',i,j⟩ := t
      have v : String.anyAux s' j (fun c => !c.isDigit) i = false := by
        simpa [Substring.isNat,Substring.all,Substring.any] using ok
      simp only [Int.natAbs_neg,Int.natAbs_ofNat]
      have r := parseDigits 0 0 v (by decide)
      rw [Nat.zero_add] at r
      exact Nat.lt_of_lt_of_le r (Nat.pow_le_pow_right (by decide) e')
    · contradiction
  · rename_i e
    rw [if_neg e]
    unfold String.toNat? at h;split at h
    · rename_i ok
      cases h
      have v : String.anyAux s s.endPos (fun c => !c.isDigit) 0 = false := by
        simpa [String.all,String.any] using (Bool.and_eq_true_iff.mp ok).2
      have r := parseDigits 0 0 v (by decide)
      rw [Nat.zero_add] at r
      exact r
    · contradiction

theorem asciiDec (n : Nat) : (Nat.digitChar (n%10)).utf8Size = 1 := by
  have h : n%10 < 10 := Nat.mod_lt _ (by decide)
  generalize n%10 = m at *
  exact (show ∀ i : Fin 10, (Nat.digitChar i.val).utf8Size = 1 by decide) ⟨m,h⟩

theorem printNat {n b : Nat} (p : 0 < b) (h : n < 10^b) :
    n.repr.utf8ByteSize ≤ b := by
  suffices aux : ∀ fuel n b ds, 0 < b → n < 10^b →
      String.utf8ByteSize.go (Nat.toDigitsCore 10 fuel n ds) ≤ b + String.utf8ByteSize.go ds from
    aux (n+1) n b [] p h
  intro fuel
  induction fuel with
  | zero => intro n b ds p h;exact Nat.le_add_left _ _
  | succ fuel ih =>
    intro n b ds p h
    cases b with
    | zero => contradiction
    | succ b =>
      rw [Nat.toDigitsCore.eq_2]
      split
      · rw [String.utf8ByteSize.go,asciiDec];omega
      · rename_i ne
        rw [Nat.pow_succ] at h
        have d := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr h
        have pos : 0 < b := by cases b with
          | zero => rw [Nat.pow_zero] at d;omega
          | succ => omega
        apply Nat.le_trans (ih _ b _ pos d)
        rw [String.utf8ByteSize.go,asciiDec];omega

theorem printInt {n : Int} {b : Nat} (p : 0 < b) (h : n.natAbs < 10^b) :
    digits (toString n) ≤ b := by
  cases n with
  | ofNat n => exact Nat.le_trans (digitLe _) (printNat p h)
  | negSucc n =>
    change digits ("-" ++ (n+1).repr) ≤ b
    generalize he : (n+1).repr = s
    have bound := printNat (n:=n+1) p h
    rw [he] at bound
    cases s with
    | mk cs =>
      unfold digits
      rw [if_pos (by rfl)]
      change String.utf8ByteSize.go ('-'::cs) - 1 ≤ b
      rw [String.utf8ByteSize.go]
      change String.utf8ByteSize.go cs + 1 - 1 ≤ b
      simpa using bound
end Carry
