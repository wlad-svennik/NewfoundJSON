import IndexedGenerate

namespace Carry.Gen.Incremental
open Depth Indexed Std

/-- Hashes are only hints for scheduling. An equal hash wakes both
    readers. The fact store still compares full keys. -/
inductive Slot where
  | port (k : Fact)
  | group (k : Group)
  | position (i : Int)
  deriving Hashable

abbrev Deps := List UInt64

def writes (r : Fact) : Deps :=
  [hash (Slot.port (key r)), hash (Slot.group (group r)), hash (Slot.position r.index)]

def Clean (r : Fact) (ks : Deps) := ∀ k ∈ ks, k ∉ writes r

theorem clean_append (r a b) : Clean r (a ++ b) ↔ Clean r a ∧ Clean r b := by
  simp only [Clean,List.forall_mem_append]

/-- The support is discovered while the query runs. It protects the
    result AND the support itself under an unrelated insertion. -/
structure Op (α : Type) where
  read : Store → α × Deps
  stable : ∀ s r, Clean r (read s).2 → read (push s r) = read s

variable {α β : Type}
def value (s : Store) (q : Op α) := (q.read s).1

def constQ (v : α) : Op α := ⟨fun _ => (v,[]),fun _ _ _ => rfl⟩

def thenQ (q : Op α) (f : α → Op β) : Op β where
  read s :=
    let x := q.read s
    let y := (f x.1).read s
    (y.1,x.2 ++ y.2)
  stable := by
    intro s r h
    obtain ⟨l,k⟩ := (clean_append _ _ _).mp h
    dsimp only
    rw [q.stable _ _ l,(f _).stable _ _ k]

def query (k : Slot) (f : Store → α)
    (h : ∀ s r, hash k ∉ writes r → f (push s r) = f s) : Op α where
  read s := (f s,[hash k])
  stable s r e := by rw [h _ _ (e _ (.head _))]

def getPort (p : Dest) : Op Port :=
  query (.port (p (sc 0))) (fun s => port s p) (by
    intro s r h
    have e : key r ≠ p (sc 0) := by intro e;apply h;rw [← e];exact .head _
    simp [port,push,HashMap.getD_insert,e])

def getGroup (g : Group) : Op DB :=
  query (.group g) (fun s => bucket s g) (by
    intro s r h
    have e : group r ≠ g := by intro e;apply h;rw [← e];exact .tail _ (.head _)
    simp [bucket,push,HashMap.getD_insert,e])

def getCol (xs : Port) (i : Nat) : Op Port :=
  query (.position i) (fun s => Indexed.project s xs i) (by
    intro s r h
    have e : r.index ≠ ↑i := by intro e;apply h;rw [← e];exact .tail _ (.tail _ (.head _))
    unfold Indexed.project push
    dsimp only
    split <;> simp [HashMap.getD_insert,e])

/-- A closure copy observes the captured slots at this site. A single
    dependency handles all tests against the capture relation. -/
def capturesAt (i : Nat) : Op (Nat → Bool) :=
  query (.group (.captures i)) (fun s j => s.seen.contains (capture i j)) (by
    intro s r h
    funext j
    have e : r ≠ capture i j := by
      intro e;subst r;apply h;exact .tail _ (.head _)
    simp [push,HashSet.contains_insert,e,Ne.symm e])

abbrev Action := Op DB
def append (a b : Action) : Action where
  read s :=
    let x := a.read s
    let y := b.read s
    (x.1 ++ y.1,x.2 ++ y.2)
  stable := by
    intro s r h
    obtain ⟨l,k⟩ := (clean_append _ _ _).mp h
    dsimp only
    rw [a.stable _ _ l,b.stable _ _ k]

infixr:65 " <++> " => append
def putRow (r : Fact) := constQ [r]
def idle : Action := constQ []
def over (xs : List α) (f : α → Action) : Action :=
  xs.foldr (fun x a => f x <++> a) idle
def visit (q : Op (List α)) (f : α → Action) := thenQ q (fun xs => over xs f)

@[simp] theorem val_const (s) (x : α) : value s (constQ x) = x := rfl
@[simp] theorem val_then (s) (q : Op α) (f : α → Op β) :
    value s (thenQ q f) = value s (f (value s q)) := rfl
@[simp] theorem val_port (s p) : value s (getPort p) = port s p := rfl
@[simp] theorem val_group (s g) : value s (getGroup g) = bucket s g := rfl
@[simp] theorem val_col (s xs i) : value s (getCol xs i) = Indexed.project s xs i := rfl
@[simp] theorem val_captures (s i) :
    value s (capturesAt i) = fun j => s.seen.contains (capture i j) := rfl
@[simp] theorem val_append (s a b) :
    value s (a <++> b) = value s a ++ value s b := rfl
@[simp] theorem val_over (s) (xs : List α) (f : α → Action) :
    value s (over xs f) = xs.flatMap (fun x => value s (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,← ih];rfl

theorem loop_rows (xs : List α) (f : α → Batch) :
    (loop xs f).rows = xs.flatMap fun x => (f x).rows := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,← ih];rfl

theorem join_rows (a b) : (a <+> b).rows = a.rows ++ b.rows := rfl
theorem restricted_rows (s g f) :
    (restricted s g f).rows = (bucket s g).flatMap fun r => (f r).rows :=
  loop_rows _ _

end Carry.Gen.Incremental
