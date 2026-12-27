import Objects

/- A merge may move, overwrite or combine fields. Every key in its result
   already occurs among the permitted names, including inside a fallback. -/
namespace Hierarchy
open Bridge

def KeyOK (ks : List String) : E → Prop
  | .cell k x y => (∀ s, k = some s → s ∈ ks) ∧ KeyOK ks x ∧ KeyOK ks y
  | .ap x y => KeyOK ks x ∧ KeyOK ks y
  | .obj x | .lam _ x | .ref _ x => KeyOK ks x
  | _ => True

private def KeyFields (ks : List String) (xs : Fields) : Prop :=
  ∀ z ∈ xs, z.1 ∈ ks ∧ KeyOK ks z.2

variable {ks : List String} {xs ys : Fields}

private theorem key_pack : KeyOK ks (fields xs) ↔ KeyFields ks xs := by
  induction xs with
  | nil => simp [fields, KeyFields, KeyOK]
  | cons z xs ih =>
    change KeyOK ks (.cell (some z.1) z.2 (fields xs)) ↔ _
    simp [KeyOK, ih, KeyFields, and_assoc]

private theorem key_table {f} : KeyOK ks (table xs f) ↔
    KeyFields ks xs ∧ ∀ b, f = some b → KeyOK ks b.2 := by
  cases f <;> simp [table, KeyOK, key_pack]

theorem key_fields {f} (h : KeyOK ks (table xs f)) :
    ∀ z ∈ xs, z.1 ∈ ks ∧ KeyOK ks z.2 :=
  (key_table.mp h).1

private theorem key_unpack {t} (h : KeyOK ks t) : KeyFields ks (unpack t) := by
  induction t <;> try (intro z hz; cases hz)
  case cell k x y _ ih =>
    cases k with
    | none => intro z hz; cases hz
    | some k =>
      rw [KeyOK] at h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨h.1 k rfl, h.2.1⟩
      · exact ih h.2.2 _ hz

private theorem key_write {k v} (h : KeyFields ks xs) (hk : k ∈ ks) (hv : KeyOK ks v) :
    KeyFields ks (write k v xs) := by
  induction xs with
  | nil => simp [write, KeyFields, hk, hv]
  | cons z xs ih =>
    rcases z with ⟨key, val⟩
    have tail : KeyFields ks xs := fun _ hz => h _ (.tail _ hz)
    intro z hz
    rw [write] at hz
    split at hz <;> rcases List.mem_cons.mp hz with rfl | hm
    · exact ⟨hk, hv⟩
    · exact tail _ hm
    · exact h _ (.head _)
    · exact ih tail _ hm

private theorem key_fold {f : Fields → String × E → Fields}
    (step : ∀ acc z, KeyFields ks acc → z.1 ∈ ks → KeyOK ks z.2 → KeyFields ks (f acc z))
    (h : KeyFields ks xs) (j : KeyFields ks ys) : KeyFields ks (xs.foldl f ys) := by
  induction xs generalizing ys with
  | nil => exact j
  | cons z xs ih =>
    obtain ⟨hk, hv⟩ := h z (.head _)
    exact ih (fun _ hz => h _ (.tail _ hz)) (step ys z j hk hv)

private theorem key_scan {f : E → E → E}
    (hf : ∀ x y, KeyOK ks x → KeyOK ks y → KeyOK ks (f x y))
    (h : KeyFields ks xs) (j : KeyFields ks ys) : KeyFields ks (scan f xs ys) := by
  have base : KeyFields ks (plainDict xs) :=
    key_fold (fun _ _ acc hk hv => key_write acc hk hv) h (by intro _ hz; cases hz)
  apply key_fold _ j base
  intro acc z old hk hv
  apply key_write old hk
  split
  · rename_i v e
    exact hf v z.2 (old _ (find_mem e)).2 hv
  · exact hv

private theorem key_nested (n : Nat) (x y : E) (hx : KeyOK ks x) (hy : KeyOK ks y) :
    KeyOK ks (nested n x y) := by
  induction n generalizing x y with
  | zero => exact hy
  | succ n ih =>
    cases x <;> cases y <;> try exact hy
    case obj.obj u v =>
      exact key_pack.mpr (key_scan ih (key_unpack (t := u) hx) (key_unpack (t := v) hy))

theorem key_merge {f g n} (h : KeyOK ks (table xs f)) (j : KeyOK ks (table ys g)) :
    KeyOK ks (deepMerge n xs ys f g) := by
  obtain ⟨left, lf⟩ := key_table.mp h
  obtain ⟨right, rf⟩ := key_table.mp j
  refine key_table.mpr ⟨key_scan (key_nested n) left right, ?_⟩
  cases g with
  | none => exact lf
  | some _ => exact rf

end Hierarchy
