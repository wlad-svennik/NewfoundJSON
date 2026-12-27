import Compose

/- Keys copies each distinct field name once. Join may copy the separator
   once per gap in the input array. All payload sizes count UTF-8 bytes. -/
namespace Hierarchy
open Bridge

private theorem str_tag : "str".utf8ByteSize = 3 := rfl

private theorem strings_size (ss : List String) :
    sz (arr (ss.map (E.lit "str"))) = (ss.map String.utf8ByteSize).sum + 5 * ss.length + 1 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change sz (.cell none (.lit "str" s) (arr (ss.map (E.lit "str")))) = _
    rw [sz, sz, str_tag, keyLen, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem bytes_mono {ss ts : List String} (h : ss.Sublist ts) :
    (ss.map String.utf8ByteSize).sum ≤ (ts.map String.utf8ByteSize).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [List.map_cons, List.sum_cons]; omega
  | cons₂ _ _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; omega

private theorem field_bytes (xs : Fields) :
    ((xs.map Prod.fst).map String.utf8ByteSize).sum + xs.length ≤ sz (fields xs) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons z xs ih =>
    change _ ≤ sz (.cell (some z.1) z.2 (fields xs))
    rw [sz, keyLen, List.map_cons, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem keys_cost (xs : Fields) (fb : Fallback) :
    sz (keyArray xs) ≤ 5 * sz (table xs fb) + 1 ∧
    1 + (keyNames xs).length ≤ 5 * sz (table xs fb) + 1 := by
  have sub := keyNames_sublist xs
  have b := bytes_mono sub
  have l := sub.length_le
  rw [List.length_map] at l
  have f := field_bytes xs
  unfold keyArray
  rw [strings_size]
  cases fb <;> simp only [table, sz] <;> omega

theorem keys_narrow {xs : Fields} {m : Nat} (h : (keyNames xs).length ≤ m) :
    Narrow m (keyArray xs) := by
  unfold keyArray
  generalize keyNames xs = names at h ⊢
  induction names with
  | nil => trivial
  | cons s ss ih =>
    change Narrow m (.cell none (.lit "str" s) (arr (ss.map (E.lit "str"))))
    rw [Narrow, ar, ar_arr, List.length_map]
    rw [List.length_cons] at h
    exact ⟨trivial, ih (by omega), h⟩

theorem keys_info (xs : Fields) (m i : Nat) (a : D i) : Info m i a (keyArray xs) := by
  cases i with
  | zero => trivial
  | succ i =>
    rw [Info]
    unfold keyArray
    induction keyNames xs with
    | nil => trivial
    | cons _ _ ih => exact ⟨trivial, ih⟩

private theorem narrow_arity {m x} (h : Narrow m x) : ar x ≤ m := by
  cases x <;> try exact Nat.zero_le _
  rw [Narrow] at h
  exact h.2.2

theorem join_size {a s m} (h : joinStrings a = some s) (q : Narrow m a) :
    sz (.lit "str" s) ≤ (m+1) * sz a + 4 := by
  obtain ⟨sep, ss, rfl, bytes⟩ := joinStrings_bound h
  let items := arr (ss.map (E.lit "str"))
  have n := narrow_arity (x := items) q.2.1.1
  unfold items at n
  rw [ar_arr, List.length_map] at n
  change sz (.lit "str" s) ≤ (m+1) * sz (.cell none (.lit "str" sep) (.cell none items .nil)) + 4
  have sep_le : sep.utf8ByteSize ≤ sz (.cell none (.lit "str" sep) (.cell none items .nil)) := by
    simp only [sz]; omega
  have total := Nat.mul_le_mul n sep_le
  rw [Nat.succ_mul]
  unfold items at *
  simp only [sz, str_tag, strings_size] at total ⊢
  omega

end Hierarchy
