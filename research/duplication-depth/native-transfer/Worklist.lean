import TrackedRules
namespace Carry.Gen.Incremental
open Depth Indexed Std

/-- A batch is already accounted for when all of its legal rows have
    arrived. Illegal rows are discarded by both algorithms. -/
def Paid (m d : Nat) (xs out : DB) :=
  ∀ r ∈ out, legal m d r = true → r ∈ xs

theorem insert_append (m d xs a b) :
    insertAll m d xs (a ++ b) = insertAll m d (insertAll m d xs a) b := by
  simp [insertAll]

theorem extends_by (m d xs out) :
    ∃ delta, insertAll m d xs out = delta ++ xs := by
  induction out generalizing xs with
  | nil => exact ⟨[],rfl⟩
  | cons a out ih =>
    obtain ⟨delta,h⟩ := ih (addFresh m d xs a)
    change ∃ ds, insertAll m d (addFresh m d xs a) out = ds ++ xs
    rw [h];unfold addFresh;split
    · exact ⟨delta ++ [a],by simp⟩
    · exact ⟨delta,rfl⟩

theorem grows (m d xs out) : xs ⊆ insertAll m d xs out := by
  obtain ⟨delta,h⟩ := extends_by m d xs out
  rw [h];exact fun _ e => List.mem_append_right _ e

theorem paid_insert (m d xs out) : Paid m d (insertAll m d xs out) out := by
  induction out generalizing xs with
  | nil => simp [Paid]
  | cons a out ih =>
    change Paid _ _ (insertAll m d (addFresh m d xs a) out) _
    intro r hr l
    rcases List.mem_cons.mp hr with e|e
    · subst r;apply grows;unfold addFresh;split
      · simp
      · rename_i h;simpa [l] using h
    exact ih _ _ e l

theorem paid_idle {m d xs out} (h : Paid m d xs out) : insertAll m d xs out = xs := by
  induction out with
  | nil => rfl
  | cons a out ih =>
    have eq : addFresh m d xs a = xs := by
      unfold addFresh
      split
      · rename_i l
        simp at l
        exact False.elim (l.2 (h a (.head _) l.1))
      · rfl
    change insertAll _ _ (addFresh m d xs a) out = _
    rw [eq];exact ih (fun r hr => h r (.tail _ hr))

def Untouched (delta : DB) (ks : Deps) := ∀ r ∈ delta, Clean r ks

theorem stable_many (q : Action) (base delta : DB)
    (h : Untouched delta (q.read (build base)).2) :
    q.read (build (delta ++ base)) = q.read (build base) := by
  induction delta with
  | nil => rfl
  | cons r rs ih =>
    specialize ih (fun x e => h x (.tail _ e))
    rw [List.cons_append,build,q.stable,ih]
    rw [ih];exact h r (.head _)

abbrev Dirty := HashSet UInt64
def changes (delta : DB) : Dirty := HashSet.ofList (delta.flatMap writes)
def hit (dirty : Dirty) (ks : Deps) : Bool := ks.any dirty.contains

theorem untouched {delta ks} (h : hit (changes delta) ks = false) : Untouched delta ks := by
  intro r e k f u
  have m : k ∈ delta.flatMap writes := List.mem_flatMap.mpr ⟨r,e,u⟩
  have : hit (changes delta) ks = true := by
    apply List.any_eq_true.mpr;exact ⟨k,f,by simp [changes,m]⟩
  simp [h] at this

/-- A pending task has no cached dependencies. A sleeping task can only
    write facts already installed, even under further unrelated writes. -/
structure Task where
  action : Action
  deps : Option Deps := none

def Safe (m d : Nat) (base paidBy : DB) (q : Action) (ks : Deps) :=
  ∀ delta, Untouched delta ks → Paid m d paidBy (value (build (delta ++ base)) q)

def Ready (m d : Nat) (xs : DB) (j : Task) :=
  ∀ ks, j.deps = some ks → Safe m d xs xs j.action ks

def evaluate (s : Store) (j : Task) : DB × Deps :=
  match j.deps with
  | some keys => ([],keys)
  | none => j.action.read s

def outputs (s : Store) (js : List Task) := js.flatMap fun j => (evaluate s j).1

theorem skip_ok {m d xs j} (h : Ready m d xs j) {ys : DB} (l : xs ⊆ ys) :
    insertAll m d ys (evaluate (build xs) j).1 =
    insertAll m d ys (value (build xs) j.action) := by
  unfold evaluate
  split
  · rename_i ks hk
    have p := h ks hk [] (by simp [Untouched])
    symm;apply paid_idle
    exact fun r hr e => l (p r hr e)
  · rfl

theorem outputs_eq {m d xs js} (h : ∀ j ∈ js, Ready m d xs j)
    (ys : DB) (l : xs ⊆ ys) :
    insertAll m d ys (outputs (build xs) js) =
    insertAll m d ys (js.flatMap fun j => value (build xs) j.action) := by
  induction js generalizing ys with
  | nil => rfl
  | cons j js ih =>
    unfold outputs at *
    rw [List.flatMap_cons,List.flatMap_cons,insert_append,insert_append,
        skip_ok (h j (.head _)) l]
    exact ih (fun a e => h a (.tail _ e)) _ (fun _ e => grows _ _ _ _ (l e))

theorem safe_after {m d xs js} (h : ∀ j ∈ js, Ready m d xs j)
    {j} (e : j ∈ js) :
    Safe m d xs (insertAll m d xs (outputs (build xs) js))
      j.action (evaluate (build xs) j).2 := by
  intro delta u r hr le
  unfold evaluate at u
  split at u
  · rename_i ks hk;exact grows _ _ _ _ (h j e ks hk delta u r hr le)
  · rename_i hk
    unfold value at hr;rw [stable_many j.action xs delta u] at hr
    apply paid_insert _ _ _ _ _ _ le
    exact List.mem_flatMap.mpr ⟨j,e,by simp only [evaluate,hk];exact hr⟩

def wake (dirty : Dirty) (q : Action) (ks : Deps) : Task :=
  ⟨q,if hit dirty ks then none else some ks⟩

theorem wake_ready {m d xs delta q ks}
    (h : Safe m d xs (delta ++ xs) q ks) :
    Ready m d (delta ++ xs) (wake (changes delta) q ks) := by
  intro ls hl
  unfold wake at hl;dsimp only at hl
  split at hl
  · contradiction
  rename_i e
  cases hl
  intro extra u
  rw [← List.append_assoc]
  apply h
  have v := untouched (Bool.eq_false_iff.mpr e)
  intro r hr
  rcases List.mem_append.mp hr with a|b
  · exact u r a
  · exact v r b

end Carry.Gen.Incremental
