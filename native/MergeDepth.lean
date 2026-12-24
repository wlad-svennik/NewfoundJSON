/- The merge recursion index is derived from the right argument.
Once that height is used, increasing the index leaves the result unchanged. -/
import Correspondence
namespace Bridge

theorem scan_congr {f g : E → E → E} (xs ys : Fields)
    (eq : ∀ kv ∈ ys, ∀ a, f a kv.2 = g a kv.2) : scan f xs ys = scan g xs ys := by
  unfold scan
  generalize plainDict xs = start
  induction ys generalizing start with
  | nil => rfl
  | cons kv ys ih =>
    simp only [List.foldl_cons]
    specialize ih (fun z hz => eq _ (.tail _ hz))
    split
    · rw [eq kv (.head _)]
      exact ih _
    · exact ih _

theorem unpack_smaller {t kv} (h : kv ∈ unpack t) : depth kv.2 < depth t := by
  induction t <;> try cases h
  case cell k x xs _ ih =>
    cases k with
    | none => cases h
    | some key =>
      rw [unpack,List.mem_cons] at h
      rw [depth]
      rcases h with rfl | h
      · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
      · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (ih h)) (Nat.le_max_right _ _))

theorem nested_stable {n m : Nat} {y : E} (hn : depth y ≤ n)
    (hm : depth y ≤ m) (x : E) : nested n x y = nested m x y := by
  induction n generalizing m x y with
  | zero =>
    cases y <;> cases m <;> try rfl
    all_goals simp [depth] at hn <;> cases x <;> rfl
  | succ n ih =>
    cases m with
    | zero =>
      cases y <;> try rfl
      all_goals simp [depth] at hm <;> cases x <;> rfl
    | succ m =>
      cases y <;> cases x <;> try rfl
      case obj.obj y x =>
        simp only [nested]
        apply congrArg E.obj
        apply congrArg fields
        apply scan_congr
        intro kv h a
        have lt := unpack_smaller h
        simp only [depth] at hn hm
        exact ih (by omega) (by omega) _

theorem unpack_fields (xs) : unpack (fields xs) = xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rcases v with ⟨k,t⟩
    change (k,t) :: unpack (fields xs) = _
    rw [ih]

theorem merge_stable (xs ys f g n) (h : depth (fields ys) ≤ n) :
    deepMerge (depth (fields ys)) xs ys f g = deepMerge n xs ys f g := by
  unfold deepMerge
  apply congrArg (fun zs => table zs (g.or f))
  apply scan_congr
  intro kv hm x
  have lt : depth kv.2 < depth (fields ys) :=
    unpack_smaller (by rwa [unpack_fields])
  exact nested_stable (Nat.le_of_lt lt) (by omega) x

#print axioms merge_stable
end Bridge
