import Compose
namespace Hierarchy.Overlay
open Bridge

-- The write and scan estimates adapt Wire.Overlay to arbitrary
-- predicates on entries, including higher-order field bounds.
def cost (size : E → Nat) (fee : String → Nat) : Fields → Nat
  | [] => 0
  | (k,v)::xs => fee k + size v + cost size fee xs

def Good (P : E → Prop) : Fields → Prop
  | [] => True
  | (k,x)::xs => P x ∧ findLast k xs = none ∧ Good P xs

def Clean (P : E → Prop) (xs : Fields) := ∀ z ∈ xs, P z.2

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

def oldSize (size : E → Nat) : Option E → Nat
  | none => 0
  | some x => size x

variable {P : E → Prop} {size : E → Nat} {fee : String → Nat}

theorem insert {xs k v} (g : Good P xs) (p : P v) :
    Good P (write k v xs) ∧
    cost size fee (write k v xs) + oldSize size (findLast k xs) ≤ cost size fee xs + (fee k + size v) := by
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

def Safe (size : E → Nat) (P : E → Prop) (f : E → E → E) := ∀ {x y}, P x → P y →
    P (f x y) ∧ size (f x y) ≤ size x + size y

theorem fold_size {base xs} (step : Fields → String × E → Fields)
    (one : ∀ {acc k v}, Good P acc → P v →
      Good P (step acc (k,v)) ∧ cost size fee (step acc (k,v)) ≤ cost size fee acc + (fee k + size v))
    (g : Good P base) (h : Clean P xs) :
    Good P (xs.foldl step base) ∧ cost size fee (xs.foldl step base) ≤ cost size fee base + cost size fee xs := by
  induction xs generalizing base with
  | nil => exact ⟨g,Nat.le_refl _⟩
  | cons a xs ih =>
    rcases a with ⟨k,v⟩
    obtain ⟨gn,hn⟩ := one (k:=k) (v:=v) g (h (k,v) (.head _))
    obtain ⟨gt,ht⟩ := ih gn (fun _ m => h _ (.tail _ m))
    rw [List.foldl_cons,cost]
    exact ⟨gt,by omega⟩

theorem Good.clean {xs} (h : Good P xs) : Clean P xs := by
  induction xs with
  | nil => intro _ m; cases m
  | cons a xs ih =>
    obtain ⟨k,x⟩ := a
    rw [Good] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact h.1
    · exact ih h.2.2 z m

theorem scan_size {f xs ys} (sf : Safe size P f) (hx : Clean P xs) (hy : Clean P ys) :
    Good P (scan f xs ys) ∧ cost size fee (scan f xs ys) ≤ cost size fee xs + cost size fee ys := by
  have base : Good P (plainDict xs) ∧ cost size fee (plainDict xs) ≤ cost size fee [] + cost size fee xs := by
    apply fold_size (size:=size) (fee:=fee) _ _ (by trivial) hx
    intro acc k v g p
    obtain ⟨h,l⟩ := insert (size:=size) (fee:=fee) (k:=k) g p
    exact ⟨h, Nat.le_trans (Nat.le_add_right ..) l⟩
  have step : Good P (scan f xs ys) ∧ cost size fee (scan f xs ys) ≤ cost size fee (plainDict xs) + cost size fee ys := by
    apply fold_size (size:=size) (fee:=fee) _ _ base.1 hy
    intro acc k v g p
    dsimp only
    cases e : findLast k acc with
    | none =>
      obtain ⟨h,l⟩ := insert (size:=size) (fee:=fee) (k:=k) g p
      exact ⟨h,Nat.le_trans (Nat.le_add_right ..) l⟩
    | some old =>
      have cl : Clean P acc := by
        exact g.clean
      obtain ⟨hp,le⟩ := sf (x:=old) (cl _ (find_mem e)) p
      obtain ⟨h,l⟩ := insert (size:=size) (fee:=fee) (k:=k) g hp
      rw [e,oldSize] at l
      exact ⟨h,by dsimp only; omega⟩
  have l := base.2
  rw [cost] at l
  exact ⟨step.1, Nat.le_trans step.2 (by omega)⟩

def fieldFee (k : String) := keyLen (some k) + 1

structure Qual (m i : Nat) (a : D i) (v : E) : Prop where
  nar : Narrow m v
  val : Value v
  info : Info m i a v

variable {m i : Nat} {a : D i} {x y : E}
def drop : (i : Nat) → D i → D (i-1)
  | 0,_ => K 0 0
  | j+1,f => f (K j 0)

theorem object {v : E} :
    Qual m i a (.obj v) ↔ Qual m (i-1) (drop i a) v := by
  constructor
  · rintro ⟨n,w,h⟩
    cases w
    exact ⟨by simpa only [Narrow] using n,by assumption,by cases i <;> exact h⟩
  · rintro ⟨n,w,h⟩
    exact ⟨by simpa only [Narrow] using n, .obj w,by cases i <;> exact h⟩

theorem field {k} :
    Qual m i a (.cell (some k) x y) ↔ Qual m i a x ∧ Qual m i a y := by
  constructor
  · rintro ⟨n,w,h⟩
    rw [Narrow] at n
    cases w
    refine ⟨⟨n.1,by assumption,?_⟩,⟨n.2.1,by assumption,?_⟩⟩ <;>
      cases i <;> first | trivial | (rw [Info,Walk] at h;exact h.1) | (rw [Info,Walk] at h;exact h.2)
  · rintro ⟨p,q⟩
    refine ⟨by simp only [Narrow,ar];exact ⟨p.nar,q.nar,Nat.zero_le _⟩,
      .cell p.val q.val,?_⟩
    cases i with
    | zero => trivial
    | succ i => rw [Info,Walk]; exact ⟨p.info,q.info⟩

theorem unpack_qual {v} (h : Qual m i a v) : Clean (Qual m i a) (unpack v) := by
  induction v <;> try exact fun _ l => by cases l
  case cell k x t _ ih =>
    cases k with
    | none => intro _ l;cases l
    | some k =>
      obtain ⟨u,v⟩ := field.mp h
      rw [unpack]
      intro z l
      rcases List.mem_cons.mp l with rfl|l
      · exact u
      · exact ih v _ l

theorem pack_qual {xs} : Qual m i a (fields xs) ↔ Clean (Qual m i a) xs := by
  induction xs with
  | nil =>
    constructor
    · intro _ z l;cases l
    · intro _; exact ⟨trivial,.nil,by cases i <;> trivial⟩
  | cons z zs ih =>
    change Qual _ _ _ (.cell (some z.1) z.2 (fields zs)) ↔ _
    rw [field,ih]
    simp [Clean]

theorem pack_cost (xs) : sz (fields xs) = cost sz fieldFee xs + 1 := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨k,x⟩ := z
    change sz (.cell _ _ (fields zs)) = _
    rw [sz,ih,cost];dsimp [fieldFee];omega

theorem unpack_cost (e) : cost sz fieldFee (unpack e)+1 ≤ sz e := by
  induction e <;> try (simp only [unpack,cost,fieldFee,sz];omega)
  case cell k x y _ ih =>
    cases k <;> simp only [unpack,cost,fieldFee,sz] <;> omega

theorem nested_safe (n : Nat) : Safe sz (Qual m i a) (nested n) := by
  induction n generalizing i with
  | zero => intro x y _ h; exact ⟨h,Nat.le_add_left ..⟩
  | succ n ih =>
    intro x y p q
    cases x <;> cases y <;> try exact ⟨q,Nat.le_add_left ..⟩
    case obj.obj x y =>
      obtain ⟨g,l⟩ := scan_size (fee:=fieldFee) ih (unpack_qual (object.mp p)) (unpack_qual (object.mp q))
      refine ⟨object.mpr (pack_qual.mpr g.clean),?_⟩
      rw [nested,sz,sz,sz,pack_cost]
      have := unpack_cost x; have := unpack_cost y;omega

theorem table_qual {xs f} (v : V m i a (table xs f)) :
    Clean (Qual m (i-1) (drop i a)) xs := by
  have h : V m i a (.obj (fields xs)) := by
    cases f with
    | none => exact v
    | some r => obtain ⟨_,_⟩ := r; exact val_head v
  exact pack_qual.mp (object.mp ⟨h.narrow,h.value,h.info⟩)

theorem merged {xs ys f g n} (u : V m i a (table xs f)) (v : V m i a (table ys g)) :
    V m i (plus i a a) (deepMerge n xs ys f g) := by
  obtain ⟨d,s⟩ := scan_size (fee:=fieldFee) (nested_safe n) (table_qual u) (table_qual v)
  have r : Qual m i a (.obj (fields (scan (nested n) xs ys))) :=
    object.mpr (pack_qual.mpr d.clean)
  have z : sz (deepMerge n xs ys f g) ≤ read i (plus i a a) := by
    have p := u.size; have q := v.size
    cases f <;> cases g <;>
      simp only [deepMerge,table,Option.or,sz,pack_cost,read_plus,keyLen] at p q ⊢ <;> omega
  have hv : V m i (plus i a a) (.obj (fields (scan (nested n) xs ys))) := by
    refine ⟨?_,r.nar,r.val,info_mono (Below.left ..) r.info⟩
    cases f <;> cases g <;> simp only [deepMerge,Option.or,table,sz,keyLen] at z ⊢ <;> omega
  cases g with
  | some t =>
    obtain ⟨p,b⟩ := t
    have l := v.narrow
    simp only [table,Narrow,ar] at l
    exact cell_val hv (grow (val_tail v) (Below.right ..)) l.2.2 z
  | none =>
    cases f with
    | none => exact hv
    | some t =>
      obtain ⟨p,b⟩ := t
      have l := u.narrow
      simp only [table,Narrow,ar] at l
      exact cell_val hv (grow (val_tail u) (Below.left ..)) l.2.2 z

end Hierarchy.Overlay
