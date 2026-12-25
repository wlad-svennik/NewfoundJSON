import ScanTime
namespace Native.Text
open Bridge Carry

theorem drop_le (s : String) : (s.drop 1).utf8ByteSize ≤ s.utf8ByteSize := by
  have tail (xs i j) :
      String.utf8ByteSize.go (String.extract.go₂ xs i j) ≤ String.utf8ByteSize.go xs := by
    induction xs generalizing i with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      rw [String.extract.go₂.eq_2]
      split
      · exact Nat.zero_le _
      · simp only [String.utf8ByteSize.go];exact Nat.add_le_add_right (ih _) _
  have pre (xs i j k) :
      String.utf8ByteSize.go (String.extract.go₁ xs i j k) ≤ String.utf8ByteSize.go xs := by
    induction xs generalizing i with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      rw [String.extract.go₁.eq_2];split
      · exact tail _ _ _
      · rw [String.utf8ByteSize.go]; exact Nat.le_trans (ih _) (Nat.le_add_right _ _)
  cases s
  simp only [String.drop,Substring.drop,String.toSubstring,Substring.toString,String.extract]
  split
  · exact Nat.zero_le _
  · exact pre _ _ _ _

theorem parsed_float {s y} (h : Num.parse s = .ok y) :
    ∃ x, Num.binary x = .ok y := by
  simp only [Num.parse,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  repeat' first | contradiction | exact ⟨_,h⟩ | (cases h;exact ⟨⟨0,1,_⟩,rfl⟩) | split at h

noncomputable def atomRate (m : Nat) := 10+m+floatLimit

theorem literal_size {s x} (h : literal s = .ok x) : bytes x ≤ atomRate s.utf8ByteSize := by
  simp only [literal,bind,Except.bind,pure,Except.pure] at h
  have d := drop_le s
  have fl (q : Num.Q) (e : Num.parse s = .ok q) : (Num.render q).utf8ByteSize ≤ floatLimit := by
    obtain ⟨_,k⟩ := parsed_float e;exact floatSmall k
  repeat' first | contradiction | split at h | (cases h;done)
  all_goals
    try (rename_i q e; have z := fl q e)
    cases h
    simp only [atomRate,bytes,nodes,content,
      show "bool".utf8ByteSize = 4 from rfl,show "null".utf8ByteSize = 4 from rfl,
      show "int".utf8ByteSize = 3 from rfl,show "str".utf8ByteSize = 3 from rfl,
      show "float".utf8ByteSize = 5 from rfl] at *
    omega

def valSize : Val → Nat
  | .tm x => bytes x
  | .pat p => pins p + pBytes p
  | .name t => t.utf8ByteSize

def pile (s : Stack) :=
  (s.1.map valSize).sum + parsedSize s.2 .nil

set_option maxHeartbeats 2000000 in
theorem reduce_size {t op s z} (h : reduce t op s = .ok z) :
    pile z ≤ pile s + atomRate t.utf8ByteSize := by
  obtain ⟨vs,ds⟩ := s
  unfold reduce at h
  dsimp only at h
  simp only [Except.map] at h
  split at h
  all_goals
    repeat' first | contradiction | split at h
  all_goals
    try (rename_i v ht; have size := literal_size ht)
    cases h
    have := drop_le t
    simp only [pile,List.map_cons,List.sum_cons,valSize,parsedSize,bytes,nodes,content,pins,
      pBytes,keyWidth,atomRate,show "neg".utf8ByteSize = 3 from rfl] at *
    omega
end Native.Text
