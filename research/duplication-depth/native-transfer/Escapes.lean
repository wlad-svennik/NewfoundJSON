import Gate
namespace Carry
open Bridge Native
theorem catBytes (a b : String) :
    (a ++ b).utf8ByteSize = a.utf8ByteSize + b.utf8ByteSize := by
  cases a with | mk xs =>
  cases b with | mk ys =>
  change String.utf8ByteSize.go (xs++ys) = String.utf8ByteSize.go xs + String.utf8ByteSize.go ys
  induction xs <;> simp only [List.nil_append,List.cons_append,String.utf8ByteSize.go] <;> omega

theorem pushBytes (a : String) (c : Char) :
    (a.push c).utf8ByteSize ≤ a.utf8ByteSize + 4 := by
  change (a ++ String.mk [c]).utf8ByteSize ≤ _
  rw [catBytes]
  exact Nat.add_le_add_left (by change 0+c.utf8Size ≤ 4;simpa using c.utf8Size_le_four) _

theorem hexBytes (s : String) (n : Nat) :
    (hex s n).utf8ByteSize ≤ s.utf8ByteSize+18 := by
  unfold hex
  simp only [List.foldl_cons,List.foldl_nil]
  iterate 4 apply Nat.le_trans (pushBytes _ _);apply Nat.add_le_add_right
  rw [catBytes];exact Nat.le_refl _

theorem foldBytes (f : String → Char → String)
    (inc : ∀ s c, (f s c).utf8ByteSize ≤ s.utf8ByteSize+36)
    (s : String) (i j : String.Pos) (a : String) :
    (String.foldlAux f s j i a).utf8ByteSize ≤ a.utf8ByteSize + 36*(j.byteIdx-i.byteIdx) := by
  rw [String.foldlAux.eq_1]
  split
  · rename_i h
    change i.byteIdx < j.byteIdx at h
    have := String.lt_next s i
    exact Nat.le_trans (foldBytes f inc s (s.next i) j (f a (s.get i))) (by
      have := inc a (s.get i);omega)
  · omega
termination_by j.byteIdx - i.byteIdx
decreasing_by have := String.lt_next s i;omega

theorem quoteBytes (s : String) : (quote s).utf8ByteSize ≤ 5+36*s.utf8ByteSize := by
  unfold quote String.foldl
  apply Nat.le_trans (pushBytes _ _)
  apply Nat.le_trans (Nat.add_le_add_right (foldBytes _ ?_ _ _ _ _) _)
  · change 1+36*(s.utf8ByteSize-0)+4 ≤ _;omega
  · intro a c
    split
    all_goals first | (rw [catBytes]; exact Nat.add_le_add_left (by decide) _) | skip
    dsimp only
    split
    · apply Nat.le_trans (hexBytes _ _)
      apply Nat.le_trans (Nat.add_le_add_right (hexBytes _ _) 18)
      omega
    · split
      · exact Nat.le_trans (hexBytes _ _) (by omega)
      · exact Nat.le_trans (pushBytes _ _) (by omega)

theorem padBytes (d : Nat) : (pad d).utf8ByteSize = 1+2*d := by
  rw [pad,catBytes]
  congr 1
  change String.utf8ByteSize.go (List.replicate (2*d) ' ') = _
  generalize 2*d = k
  induction k <;> simp_all [List.replicate_succ,String.utf8ByteSize.go,show ' '.utf8Size = 1 from rfl]

theorem patternPrint (p : P) (inside : Bool) :
    (fmtPattern p inside).utf8ByteSize ≤ pBytes p + 4*pins p := by
  induction p generalizing inside with
  | hi | lo => simp [fmtPattern,pBytes]
  | nil => cases inside <;> decide
  | cons a b ih ik =>
    have := ih false
    have := ik true
    cases inside <;> cases b <;> rw [@fmtPattern.eq_def _ _] <;>
      simp only [pBytes,pins,if_true,Bool.false_eq_true,if_false,catBytes,
        show "".utf8ByteSize = 0 from rfl, show ", ".utf8ByteSize = 2 from rfl,
        show "[".utf8ByteSize = 1 from rfl,show "]".utf8ByteSize = 1 from rfl] at * <;> omega
end Carry
