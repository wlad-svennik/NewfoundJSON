/- Keyed object operations. A dictionary keeps the first insertion position
of a key and the most recent value. Only two plain objects merge recursively. -/
import Named
namespace Bridge
open NewfoundJSON

abbrev Fields := List (String × E)
abbrev Fallback := Option (P × E)
def fields (xs : Fields) := xs.foldr (fun kv t => E.cell (some kv.1) kv.2 t) E.nil

def table (xs : Fields) : Fallback → E
  | none => .obj (fields xs)
  | some (p,b) => .cell none (.obj (fields xs)) (.lam p b)

def payload (ρ : Env) (xs : Fields) := xs.map (fun kv => erase ρ kv.2)
theorem erase_fields (ρ xs) : erase ρ (fields xs) = Language.array (payload ρ xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change pair _ (erase ρ (fields xs)) = pair _ (Language.array (payload ρ xs))
    rw [ih]

def findLast (key : String) : Fields → Option E
  | [] => none
  | (k,v)::xs => (findLast key xs).or (if k = key then some v else none)

/-- Keep only the latest match while scanning a long record. -/
private def track (key : String) (best : Option E) : Fields → Option E
  | [] => best
  | (k,v)::xs => track key (if k = key then some v else best) xs

private theorem track_eq (key best xs) :
    track key best xs = (findLast key xs).or best := by
  induction xs generalizing best with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    rw [track,ih,findLast]
    split <;> cases findLast key xs <;> rfl

private def findLastFast (key xs) := track key none xs
@[csimp] private theorem findLast_eq_fast : findLast = findLastFast := by
  funext key xs
  rw [findLastFast,track_eq]
  cases findLast key xs <;> rfl

theorem find_mem {key xs v} (h : findLast key xs = some v) : (key,v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases a with ⟨k,w⟩
    cases e : findLast key xs with
    | none =>
      by_cases he : k = key
      · subst k; simp [findLast,e] at h; subst w; simp
      · simp [findLast,e,he] at h
    | some u =>
      simp [findLast,e] at h
      subst u
      exact .tail _ (ih e)

theorem find_payload {key xs v} (h : findLast key xs = some v) (ρ) :
    erase ρ v ∈ payload ρ xs :=
  List.mem_map.mpr ⟨(key,v),find_mem h,rfl⟩

def write (key : String) (val : E) : Fields → Fields
  | [] => [(key,val)]
  | (k,v)::xs => if k = key then (key,val)::xs else (k,v)::write key val xs

def plainDict (xs : Fields) : Fields :=
  xs.foldl (fun acc kv => write kv.1 kv.2 acc) []

def scan (f : E → E → E) (base over : Fields) : Fields :=
  over.foldl (fun acc kv =>
    let next := match findLast kv.1 acc with
    | some old => f old kv.2
    | none => kv.2
    write kv.1 next acc) (plainDict base)

def unpack : E → Fields
  | .cell (some k) x xs => (k,x)::unpack xs
  | _ => []

/-- A recursion index for nested merges. At zero an unresolved collision
takes the right side. The proof covers every index. -/
def nested : Nat → E → E → E
  | 0, _, y => y
  | n+1, .obj x, .obj y => .obj (fields (scan (nested n) (unpack x) (unpack y)))
  | _+1, _, y => y

def deepMerge (n : Nat) (xs ys : Fields) (f g : Fallback) : E :=
  table (scan (nested n) xs ys) (g.or f)

section
variable {a b : Tm} {ρ : Env} {xs ys : Fields}

def Avail (a b : Tm) (ρ : Env) (xs : Fields) :=
  ∀ z ∈ xs, Mix a b (erase ρ z.2)

theorem Avail.pack (h : Avail a b ρ xs) : Mix a b (erase ρ (fields xs)) := by
  induction xs with
  | nil => exact .nil
  | cons z xs ih =>
    exact .pack (h z (.head _)) (ih (fun kv hk => h _ (.tail _ hk)))

theorem split_pair {s t} (h : Mix a b (pair s t)) : Mix a b s ∧ Mix a b t :=
  ⟨.combine h .right (.lhead .left), .combine h .right (.ltail .left)⟩

theorem from_fields (h : Mix a b (erase ρ (fields xs))) : Avail a b ρ xs := by
  induction xs with
  | nil => intro z hz; cases hz
  | cons z xs ih =>
    have parts := split_pair (s := erase ρ z.2) (t := erase ρ (fields xs)) h
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact parts.1
    · exact ih parts.2 w hw

theorem unpack_ok {x} (h : Mix a b (erase ρ x)) : Avail a b ρ (unpack x) := by
  induction x <;> try (intro w hw; cases hw)
  case cell k x xs _ ih =>
    cases k with
    | none => intro w hw; cases hw
    | some key =>
      have parts := split_pair (s := erase ρ x) (t := erase ρ xs) h
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact parts.1
      · exact ih parts.2 w hw

theorem Avail.write_ok (h : Avail a b ρ xs) {v} (hv : Mix a b (erase ρ v)) (k) :
    Avail a b ρ (write k v xs) := by
  induction xs with
  | nil =>
    intro w hw
    simp only [write,List.mem_singleton] at hw
    subst w; exact hv
  | cons z xs ih =>
    rcases z with ⟨key,val⟩
    have tail : Avail a b ρ xs := fun w hw => h _ (.tail _ hw)
    intro w hw
    rw [write] at hw
    split at hw <;> rcases List.mem_cons.mp hw with rfl|e
    · exact hv
    · exact tail _ e
    · exact h _ (.head _)
    · exact ih tail _ e

theorem Avail.fold {f : Fields → String × E → Fields}
    (step : ∀ acc z, Avail a b ρ acc → Mix a b (erase ρ z.2) → Avail a b ρ (f acc z))
    (h : Avail a b ρ xs) (g : Avail a b ρ ys) : Avail a b ρ (xs.foldl f ys) := by
  induction xs generalizing ys with
  | nil => exact g
  | cons kv xs ih =>
    exact ih (fun w hw => h _ (.tail _ hw)) (step ys kv g (h kv (.head _)))

theorem Avail.plain (h : Avail a b ρ xs) : Avail a b ρ (plainDict xs) :=
  Avail.fold (fun _ z g hz => g.write_ok hz z.1) h (by intro _ h; cases h)

theorem scan_ok {f : E → E → E}
    (hf : ∀ x y, Mix (erase ρ x) (erase ρ y) (erase ρ (f x y)))
    (h : Avail a b ρ xs) (g : Avail a b ρ ys) : Avail a b ρ (scan f xs ys) := by
  apply Avail.fold _ g h.plain
  intro acc kv old hv
  apply old.write_ok
  split
  · rename_i w hw
    exact .combine (old _ (find_mem hw)) hv (hf w kv.2)
  · exact hv

theorem nested_ok (ρ n x y) :
    Mix (erase ρ x) (erase ρ y) (erase ρ (nested n x y)) := by
  induction n generalizing x y with
  | zero => exact .right
  | succ n ih =>
    cases x <;> cases y <;> try exact .right
    case obj.obj u v =>
      exact .inside (Avail.pack (scan_ok ih
        (unpack_ok (x := u) .left) (unpack_ok (x := v) .right)))

theorem project_table {fb} (h : Mix a b (erase ρ (table xs fb))) :
    Mix a b (obj (erase ρ (fields xs))) := by
  cases fb with
  | none => exact h
  | some f => exact (split_pair (s := obj (erase ρ (fields xs)))
       (t := erase ρ (.lam f.1 f.2)) h).1

theorem project_default {p t} (h : Mix a b (erase ρ (table xs (some (p,t))))) :
    Mix a b (erase ρ (.lam p t)) :=
  (split_pair (s := obj (erase ρ (fields xs))) (t := erase ρ (.lam p t)) h).2

theorem deep_merge_sound (ρ n xs ys f g) :
    Mix (erase ρ (table xs f)) (erase ρ (table ys g))
      (erase ρ (deepMerge n xs ys f g)) := by
  let a := erase ρ (table xs f)
  let b := erase ρ (table ys g)
  have main : Mix a b (obj (erase ρ (fields (scan (nested n) xs ys)))) :=
    .combine (project_table (xs := xs) (fb := f) .left)
      (project_table (xs := ys) (fb := g) .right)
      (.inside (Avail.pack (scan_ok (nested_ok ρ n) (from_fields .left) (from_fields .right))))
  cases g with
  | some fb => exact .pack main (project_default (xs := ys) (p := fb.1) (t := fb.2) .right)
  | none =>
    cases f with
    | some fb => exact .pack main (project_default (xs := xs) (p := fb.1) (t := fb.2) .left)
    | none => exact main
end
end Bridge
