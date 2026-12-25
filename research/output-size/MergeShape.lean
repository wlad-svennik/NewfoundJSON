import MergeCost
namespace Wire.Overlay
open Bridge Native

abbrev Shapes := List (String × S)

inductive Sync : Shapes → Fields → Prop where
  | nil : Sync [] []
  | cons : Fits s v → Sync ss vs → Sync ((k,s)::ss) ((k,v)::vs)

def readFields : S → Option Shapes
  | .nil => some []
  | .cell (some k) a b => ((k,a) :: ·) <$> readFields b
  | _ => none

def pack : Shapes → S
  | [] => .nil
  | (k,s)::xs => .cell (some k) s (pack xs)

theorem read_ok {s t ss} (h : Fits s t) (ok : readFields s = some ss) : Sync ss (unpack t) := by
  induction s generalizing ss t <;> try cases ok
  case nil => rw [Fits] at h; subst t; exact .nil
  case cell k x xs _ ih =>
    cases k <;> try cases ok
    rw [Fits] at h
    obtain ⟨_,_,rfl,hx,ht⟩ := h
    rw [readFields,Option.map_eq_some] at ok
    obtain ⟨_,e,rfl⟩ := ok
    exact .cons hx (ih ht e)

theorem Sync.pack {a xs} (h : Sync a xs) : Fits (Overlay.pack a) (fields xs) := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    rw [Overlay.pack,Fits]; exact ⟨_,_,rfl,hx,ih⟩

def get (key : String) : Shapes → Option S
  | [] => none
  | (k,v)::xs => (get key xs).or (if k = key then some v else none)

def put (key : String) (s : S) : Shapes → Shapes
  | [] => [(key,s)]
  | (k,v)::xs => if k = key then (key,s)::xs else (k,v)::put key s xs

theorem Sync.put_ok {a xs s v} (h : Sync a xs) (p : Fits s v) (key) :
    Sync (put key s a) (write key v xs) := by
  induction h with
  | nil => exact .cons p .nil
  | cons hx ht ih =>
    rw [put,write]; split
    · exact .cons p ht
    · exact .cons hx ih

def Found : Option S → Option E → Prop
  | none, none => True
  | some s, some v => Fits s v
  | _, _ => False

theorem Sync.get_ok {a xs} (h : Sync a xs) (k) : Found (get k a) (findLast k xs) := by
  induction h with
  | nil => trivial
  | cons hx ht ih =>
    rw [get,findLast]
    generalize get k _ = u at *
    generalize findLast k _ = v at *
    cases u <;> cases v <;> try contradiction
    · split
      · exact hx
      · trivial
    · exact ih

def base (a : Shapes) := a.foldl (fun acc kv => put kv.1 kv.2 acc) []
def overlay (f : S → S → S) (a b : Shapes) :=
  b.foldl (fun acc kv =>
    let next := match get kv.1 acc with
    | some old => f old kv.2
    | none => kv.2
    put kv.1 next acc) (base a)

theorem Sync.base_ok {a xs} (h : Sync a xs) : Sync (base a) (plainDict xs) := by
  unfold base plainDict
  suffices ∀ {u v}, Sync u v → Sync (a.foldl (fun acc kv => put kv.1 kv.2 acc) u)
      (xs.foldl (fun acc kv => write kv.1 kv.2 acc) v) from this .nil
  induction h with
  | nil => exact fun g => g
  | cons hx ht ih => exact fun g => ih (g.put_ok hx _)

theorem scan_ok {a b xs ys n f} (p : Sync a xs) (q : Sync b ys)
    (ih : ∀ {s t x y}, Fits s x → Fits t y → depth y ≤ n → Fits (f s t) (nested n x y))
    (small : ∀ kv ∈ ys, depth kv.2 ≤ n) :
    Sync (overlay f a b) (scan (nested n) xs ys) := by
  unfold overlay scan
  have g := p.base_ok
  generalize base a = u at *
  generalize plainDict xs = v at *
  induction q generalizing u v with
  | nil => exact g
  | @cons t y b ys key hy _ step =>
    simp only [List.foldl_cons]
    apply step (fun _ m => small _ (.tail _ m))
    apply Sync.put_ok g
    have h := g.get_ok key
    generalize get key u = os at *
    generalize findLast key v = ov at *
    cases os <;> cases ov <;> try contradiction
    · exact hy
    · exact ih h hy (small _ (.head _))

def combined (a b : S) : S := .cap (.plus (width a) (width b))

theorem combined_ok {s t x y} (a : Fits s x) (b : Fits t y) (n) :
    Fits (combined s t) (nested n x y) := by
  obtain ⟨p,h⟩ := nested_safe n a.pure b.pure
  rw [combined,Fits]
  exact ⟨p, Nat.le_trans h (Nat.add_le_add (bounds a false false) (bounds b false false))⟩

/-- Fuel controls precision only. Opaque collisions use the additive
    theorem for the entire remaining native recursion. -/
def mergeShape : Nat → S → S → S
  | 0, a, b => combined a b
  | m+1, .obj a, .obj b =>
    match readFields a,readFields b with
    | some xs,some ys => .obj (pack (overlay (mergeShape m) xs ys))
    | _,_ => combined (.obj a) (.obj b)
  | _+1, .cap a, b => combined (.cap a) b
  | _+1, .obj a, .cap b => combined (.obj a) (.cap b)
  | _+1, _, b => b

theorem different {s x} (h : Fits s x) (nc : ∀ b, s ≠ .cap b) (no : ∀ a, s ≠ .obj a) :
    ∀ t, x ≠ .obj t := by
  intro t e; subst x
  cases s <;> rw [Fits] at h
  case cap => exact nc _ rfl
  case obj => exact no _ rfl
  case atom => obtain ⟨_,_,e⟩ := h.1; contradiction
  case many => obtain ⟨xs,e,_⟩ := h; cases xs <;> cases e
  case cell => obtain ⟨_,_,e,_⟩ := h; contradiction
  all_goals contradiction

theorem merge_ok (m : Nat) {s t x y n} (a : Fits s x) (b : Fits t y)
    (d : depth y ≤ n) : Fits (mergeShape m s t) (nested n x y) := by
  induction m generalizing s t x y n with
  | zero => exact combined_ok a b n
  | succ m ih =>
    cases s with
    | cap => exact combined_ok a b n
    | obj u =>
      rw [Fits] at a
      obtain ⟨x,rfl,hx⟩ := a
      have ha : Fits (.obj u) (.obj x) := by rw [Fits]; exact ⟨_,rfl,hx⟩
      cases t with
      | cap => exact combined_ok ha b n
      | obj v =>
        have hb := b
        rw [Fits] at b
        obtain ⟨y,rfl,hy⟩ := b
        rw [depth] at d
        cases n with
        | zero => omega
        | succ n =>
          rw [mergeShape]; split
          · rename_i as bs h₁ h₂
            rw [nested,Fits]
            refine ⟨_,rfl,(scan_ok (read_ok hx h₁) (read_ok hy h₂) (fun a b d => ih a b d) ?_).pack⟩
            intro z hz
            have lt := unpack_smaller hz
            omega
          · exact combined_ok ha hb _
      | _ =>
        have notObj := different b (by simp) (by simp)
        have e : nested n (.obj x) y = y := by
          cases n <;> cases y <;> first | rfl | exact (notObj _ rfl).elim
        rw [e]; exact b
    | _ =>
      have notObj := different a (by simp) (by simp)
      have e : nested n x y = y := by
        cases n <;> cases x <;> first | rfl | exact (notObj _ rfl).elim
      rw [e]; exact b

theorem deep_ok {s t xs ys f g} (a : Fits s (table xs f)) (b : Fits t (table ys g)) :
    Fits (mergeShape 128 s t) (deepMerge (depth (fields ys)) xs ys f g) := by
  have p := a.pure
  have q := b.pure
  cases f <;> cases g <;> try simp [table,pureJSON] at p q
  have h := merge_ok 128 a b (Nat.le_refl _)
  simp only [table,depth,nested,unpack_fields] at h
  exact h
end Wire.Overlay
