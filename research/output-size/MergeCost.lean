import Bounds
import MergeDepth
namespace Wire.Overlay
open Bridge Native

/-- Each field pays for its key, its value and one separator. For a
    nonempty record the last separator pays for the two braces instead. -/
def cost : Fields → Nat
  | [] => 0
  | (k,v)::xs => keyCost (some k) + measure v + 2 + cost xs

theorem unpack_cost (t : E) : cost (unpack t) ≤ 2 + measure t true false := by
  induction t <;> try exact Nat.zero_le _
  case cell k x t _ ih =>
    cases k
    · exact Nat.zero_le _
    rw [unpack,cost]
    simp only [@measure.eq_def (.cell _ _ _) true false,opening,if_true,
      Bool.not_true,Bool.false_or]
    split
    · simp [unpack,cost,lastCost]; omega
    · omega

theorem fields_cost (xs : Fields) : measure (.obj (fields xs)) ≤ max 2 (cost xs) := by
  have h : xs ≠ [] → 2 + measure (fields xs) true false ≤ cost xs := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      intro _
      rcases p with ⟨k,x⟩
      change 2 + measure (.cell (some k) x (fields xs)) true false ≤ _
      rw [cost]
      simp only [@measure.eq_def (.cell _ _ _) true false,opening,if_true,
        Bool.not_true,Bool.false_or]
      split
      · unfold lastCost; simp; omega
      · rename_i ne; specialize ih (by intro e; subst xs; exact ne rfl); omega
  by_cases he : xs = []
  · subst xs; exact Nat.le_max_left ..
  · exact Nat.le_trans (h he) (Nat.le_max_right ..)

/-- The native dictionary accumulator has distinct keys even when the
    input lists have duplicates. This connects findLast to first-write. -/
def Good : Fields → Prop
  | [] => True
  | (k,x)::xs => pureJSON x = true ∧ findLast k xs = none ∧ Good xs

def Clean (xs : Fields) : Prop := ∀ z ∈ xs, pureJSON z.2 = true

theorem unpack_clean {t} (h : pureJSON t = true) : Clean (unpack t) := by
  induction t <;> try exact fun _ m => by cases m
  case cell k x xs _ ih =>
    cases k
    · exact fun _ m => by cases m
    rw [unpack]
    simp only [pureJSON,Bool.and_eq_true] at h
    intro z m
    rcases List.mem_cons.mp m with e|m
    · cases e; exact h.1
    · exact ih h.2 z m

theorem Good.pack {xs} (h : Good xs) : pureJSON (fields xs) = true := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k,x⟩
    rw [Good] at h
    exact Bool.and_eq_true_iff.mpr ⟨h.1,ih h.2.2⟩

theorem absent {k key : String} {xs} (v : E) (hne : k ≠ key)
    (h : findLast k xs = none) : findLast k (write key v xs) = none := by
  induction xs with
  | nil => simp [write,findLast,Ne.symm hne]
  | cons p xs ih =>
    rcases p with ⟨q,x⟩
    cases e : findLast k xs <;> simp [findLast,e] at h
    rw [write]; split
    · simp [findLast,e,Ne.symm hne]
    · simp [findLast,ih e,h]

def oldSize : Option E → Nat
  | none => 0
  | some x => measure x

theorem insert {xs k v} (g : Good xs) (p : pureJSON v = true) :
    Good (write k v xs) ∧
    cost (write k v xs) + oldSize (findLast k xs) ≤ cost xs + (keyCost (some k) + measure v + 2) := by
  induction xs with
  | nil => simp [write,Good,p,findLast,cost,oldSize]
  | cons a xs ih =>
    rcases a with ⟨key,x⟩
    rw [Good] at g
    rw [write,findLast,cost]
    split
    · subst key; simp [Good,g,p,cost,oldSize]; omega
    · rename_i ne
      obtain ⟨gg,le⟩ := ih g.2.2
      rw [Good,cost]
      refine ⟨⟨g.1,absent _ ne g.2.1,gg⟩,?_⟩
      simp only [if_neg ne,Option.or_none]; omega

def Safe (f : E → E → E) := ∀ {x y}, pureJSON x = true → pureJSON y = true →
    pureJSON (f x y) = true ∧ measure (f x y) ≤ measure x + measure y

theorem fold_size {base xs} (step : Fields → String × E → Fields)
    (one : ∀ {acc k v}, Good acc → pureJSON v = true →
      Good (step acc (k,v)) ∧ cost (step acc (k,v)) ≤ cost acc + (keyCost (some k) + measure v + 2))
    (g : Good base) (h : Clean xs) :
    Good (xs.foldl step base) ∧ cost (xs.foldl step base) ≤ cost base + cost xs := by
  induction xs generalizing base with
  | nil => exact ⟨g,Nat.le_refl _⟩
  | cons a xs ih =>
    rcases a with ⟨k,v⟩
    obtain ⟨gn,hn⟩ := one (k:=k) (v:=v) g (h (k,v) (.head _))
    obtain ⟨gt,ht⟩ := ih gn (fun _ m => h _ (.tail _ m))
    rw [List.foldl_cons,cost]
    exact ⟨gt,by omega⟩

theorem scan_size {f xs ys} (sf : Safe f) (hx : Clean xs) (hy : Clean ys) :
    Good (scan f xs ys) ∧ cost (scan f xs ys) ≤ cost xs + cost ys := by
  have base : Good (plainDict xs) ∧ cost (plainDict xs) ≤ cost [] + cost xs := by
    apply fold_size _ _ (by trivial) hx
    intro acc k v g p
    obtain ⟨h,l⟩ := insert (k:=k) g p
    exact ⟨h, Nat.le_trans (Nat.le_add_right ..) l⟩
  have step : Good (scan f xs ys) ∧ cost (scan f xs ys) ≤ cost (plainDict xs) + cost ys := by
    apply fold_size _ _ base.1 hy
    intro acc k v g p
    dsimp only
    cases e : findLast k acc with
    | none =>
      obtain ⟨h,l⟩ := insert (k:=k) g p
      exact ⟨h,Nat.le_trans (Nat.le_add_right ..) l⟩
    | some old =>
      have cl : Clean acc := by
        have hc := unpack_clean g.pack
        rwa [unpack_fields] at hc
      obtain ⟨hp,le⟩ := sf (x:=old) (cl _ (find_mem e)) p
      obtain ⟨h,l⟩ := insert (k:=k) g hp
      rw [e,oldSize] at l
      exact ⟨h,by dsimp only; omega⟩
  have l := base.2
  rw [cost] at l
  exact ⟨step.1, Nat.le_trans step.2 (by omega)⟩

theorem nested_safe (n : Nat) : Safe (nested n) := by
  induction n with
  | zero => intro x y _ h; exact ⟨h,Nat.le_add_left ..⟩
  | succ n ih =>
    intro x y p q
    cases x <;> cases y <;> try exact ⟨q,Nat.le_add_left ..⟩
    · rename_i a b
      obtain ⟨g,l⟩ := scan_size ih (unpack_clean (t:=a) p) (unpack_clean (t:=b) q)
      refine ⟨g.pack,Nat.le_trans (fields_cost _) ?_⟩
      have ha := unpack_cost a
      have hb := unpack_cost b
      simp only [measure]; omega
end Wire.Overlay
