import IndexedGenerate

namespace Carry.Gen.Indexed
open Std

/- Work at the boundary of the index. We count one dictionary query plus
   one visit to each row in its answer. No assumption about the number of
   machine operations inside a dictionary query is needed for these counts. -/
variable {α : Type} [DecidableEq α]

def visits (index : Fact → α) (xs : DB) (qs : List α) :=
  (qs.map fun q => (xs.filter fun r => index r == q).length).sum

theorem visits_cons (index : Fact → α) (r : Fact) (xs : DB) (qs : List α) :
    visits index (r::xs) qs = visits index xs qs + qs.count (index r) := by
  induction qs with
  | nil => simp [visits]
  | cons a qs ih =>
    unfold visits at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : index r = a
    · simp [h];omega
    · simp [h,Ne.symm h];omega

/-- If every key is requested at most c times, every stored row is
    visited at most c times, regardless of how many keys are requested. -/
theorem visits_bound (index : Fact → α) (xs : DB) (qs : List α) (c : Nat)
    (h : ∀ a, qs.count a ≤ c) : visits index xs qs ≤ xs.length*c := by
  induction xs with
  | nil =>
    unfold visits
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons,List.filter_nil,List.length_nil,Nat.zero_add]
      apply ih
      intro a
      exact Nat.le_trans (by rw [List.count_cons];omega) (h a)
  | cons a xs ih =>
    rw [visits_cons,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add ih (h _)

theorem once_per_key {qs : List α} (h : qs.Nodup) (a : α) : qs.count a ≤ 1 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp h
    by_cases e : q = a
    · subst q;simp [List.count_eq_zero_of_not_mem n]
    · simpa [List.count_cons,e] using ih t

theorem key_length (xs : DB) (q : Fact) :
    ((build xs).ports.getD q []).length = (xs.filter fun r => key r == q).length := by
  induction xs with
  | nil => simp [build]
  | cons r xs ih =>
    simp only [build,push,HashMap.getD_insert,List.filter_cons,beq_iff_eq]
    split
    · subst q;rw [List.length_cons,List.length_cons,ih]
    · exact ih

/-- One probe per key plus all the returned tags. The bound is linear in
    the size of the table and the number of distinct requested ports. -/
theorem port_work (xs : DB) (qs : List Fact) (h : qs.Nodup) :
    qs.length + (qs.map fun q => ((build xs).ports.getD q []).length).sum ≤
      qs.length + xs.length := by
  simp only [key_length]
  exact Nat.add_le_add_left (by simpa [visits] using visits_bound key xs qs 1 (once_per_key h)) _

theorem group_work (xs : DB) (qs : List Group) (h : qs.Nodup) :
    qs.length + (qs.map fun q => (bucket (build xs) q).length).sum ≤
      qs.length + xs.length := by
  simp only [bucket_build]
  exact Nat.add_le_add_left (by simpa [visits] using visits_bound group xs qs 1 (once_per_key h)) _

#print axioms port_work
#print axioms group_work
end Carry.Gen.Indexed
