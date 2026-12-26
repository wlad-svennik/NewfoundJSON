import Bounds
namespace Wire
open Bridge Native

def logicName (isOr : Bool) : String := if isOr then "Or" else "And"

/-- Symbolic programs retain binders and code, replacing data subtrees by
    size information. A hole can occur in an opaque condition. -/
inductive A where
  | data (s : S)
  | hole
  | prim (op : String)
  | var (x : String)
  | ref (t : A)
  | lam (p : P) (body : A)
  | obj (fs : A)
  | cell (key : Option String) (a b : A)
  | ap (f a : A)
  | map (f a : A)
  | filter (f a : A)
  | branch (cond yes no : A)
  | logic (isOr : Bool) (a b : A)

inductive Rep : A → E → Prop where
  | data : Fits s e → Rep (.data s) e
  | hole : Rep .hole e
  | prim : Rep (.prim op) (.fn op)
  | var : Rep (.var x) (.v x)
  | ref : Rep a e → Rep (.ref a) (.ref name e)
  | lam : Rep b e → Rep (.lam p b) (.lam p e)
  | obj : Rep a x → Rep (.obj a) (.obj x)
  | cell : Rep a x → Rep b y → Rep (.cell k a b) (.cell k x y)
  | ap : Rep f g → Rep a x → Rep (.ap f a) (.ap g x)
  | filter : Rep f g → Rep a x → Rep (.filter f a) (.ap (.ap (.fn "Filter") g) x)
  | map : Rep f g → Rep a x → Rep (.map f a) (.ap (.ap (.fn "Map") g) x)
  | branch : Rep test c → Rep a x → Rep b y →
      Rep (.branch test a b) (.ap (.fn "If") (arr [c,x,y]))
  | logic : Rep a x → Rep b y →
      Rep (.logic isOr a b) (.ap (.fn (logicName isOr)) (arr [x,y]))

def sub (x : String) (arg : A) : A → A
  | .var y => if y = x then arg else .var y
  | .lam p b => if x ∈ names p then .lam p b else .lam p (sub x arg b)
  | .ref t => .ref (sub x arg t)
  | .obj fs => .obj (sub x arg fs)
  | .cell k a b => .cell k (sub x arg a) (sub x arg b)
  | .ap a b => .ap (sub x arg a) (sub x arg b)
  | .filter a b => .filter (sub x arg a) (sub x arg b)
  | .map a b => .map (sub x arg a) (sub x arg b)
  | .branch c a b => .branch (sub x arg c) (sub x arg a) (sub x arg b)
  | .logic o a b => .logic o (sub x arg a) (sub x arg b)
  | t => t

theorem replace_none (e : E) : replace (fun _ => none) e = e := by
  induction e <;> simp [replace, *]
  case lam p b ih =>
    have : hide (names p) (fun _ => none) = (fun _ => none) := by funext x; simp [hide]
    rw [this,ih]

theorem subst_ok {t e arg v} (h : Rep t e) (ha : Rep arg v) (x : String) :
    Rep (sub x arg t) (replace (dict [(x,v)]) e) := by
  induction h with
  | data h => rw [data_replace h.pure]; exact .data h
  | hole => exact .hole
  | prim => exact .prim
  | var =>
    simp only [sub,replace,dict]
    split
    · exact ha
    · exact .var
  | ref _ ih => exact .ref ih
  | lam h ih =>
    rename_i b e p
    rw [sub,replace]; split
    · rename_i hm
      have hidden : hide (names p) (dict [(x,v)]) = (fun _ => none) := by
        funext y; by_cases hy : y = x <;> simp [hide,dict,hy,hm]
      rw [hidden,replace_none]; exact .lam h
    · rename_i hm
      have kept : hide (names p) (dict [(x,v)]) = dict [(x,v)] := by
        funext y; by_cases hy : y = x <;> simp [hide,dict,hy,hm]
      rw [kept]; exact .lam ih
  | obj _ i => exact .obj i
  | cell _ _ i j => exact .cell i j
  | ap _ _ i j => exact .ap i j
  | filter _ _ i j => exact .filter i j
  | map _ _ i j => exact .map i j
  | branch _ _ _ c i j => exact .branch c i j
  | logic _ _ i j => exact .logic i j

abbrev Store := String → A
def Supports (σ : Store) (δ : Defs) := ∀ x, Rep (σ x) (δ x)

def code (σ : Store) : E → A
  | .v x => .var x
  | .g x => .ref (σ x)
  | .lit k v => if k = "str" then .data (.key v) else .data (.atom (k == "int") (.num v.utf8ByteSize))
  | .nil => .data .nil
  | .lam p b => .lam p (code σ b)
  | .obj e => .obj (code σ e)
  | .cell k a b => .cell k (code σ a) (code σ b)
  | .ap (.fn "If") (.cell none c (.cell none x (.cell none y .nil))) =>
    .branch (code σ c) (code σ x) (code σ y)
  | .ap (.fn "And") (.cell none x (.cell none y .nil)) =>
    .logic false (code σ x) (code σ y)
  | .ap (.fn "Or") (.cell none x (.cell none y .nil)) =>
    .logic true (code σ x) (code σ y)
  | .ap (.ap (.fn "Map") f) a => .map (code σ f) (code σ a)
  | .ap (.ap (.fn "Filter") f) a => .filter (code σ f) (code σ a)
  | .ap f a => .ap (code σ f) (code σ a)
  | .fn op => .prim op
  | _ => .hole

theorem source_ok {σ δ} (h : Supports σ δ) (e : E) : Rep (code σ e) (link δ e) := by
  induction e using code.induct <;> simp only [code]
  case case1 => exact .var
  case case2 => exact .ref (h _)
  case case3 => apply Rep.data; rfl
  case case4 k v ne =>
    rw [if_neg ne]
    apply Rep.data
    simp only [Fits,link]
    exact ⟨⟨_,_,rfl⟩,fun hk => by rw [beq_iff_eq.mp hk]; rfl,by simp [measure,ne,B.val]⟩
  case case5 => apply Rep.data; rfl
  case case6 ih => exact .lam ih
  case case7 ih => exact .obj ih
  case case8 i j => exact .cell i j
  case case9 c i j => exact .branch c i j
  case case10 i j => exact .logic (isOr:=false) i j
  case case11 i j => exact .logic (isOr:=true) i j
  case case12 i j => exact .map i j
  case case13 i j => exact .filter i j
  case case14 i j => exact .ap i j
  case case15 => exact .prim
  all_goals exact .hole

/-- Later fields shadow earlier ones. An unknown tail prevents lookup. -/
def field (key : String) (prev : Option S) : S → Option S
  | .nil => prev
  | .cell (some k) a b => field key (if k = key then some a else prev) b
  | _ => none

theorem field_ok {s key xs prev out} (h : Fits s (fields xs)) (hf : field key prev s = some out) :
    (findLast key xs = none → prev = some out) ∧
    ∀ v, findLast key xs = some v → Fits out v := by
  induction xs generalizing s prev with
  | nil =>
    cases s <;> simp [field,Fits,fields,findLast] at h hf ⊢
    case nil => exact hf
    all_goals split at hf <;> contradiction
  | cons a xs ih =>
    rcases a with ⟨k,x⟩
    change Fits s (.cell (some k) x (fields xs)) at h
    cases s <;> try cases hf
    case nil.refl => rw [Fits] at h; contradiction
    case cell q y z =>
      rw [Fits] at h
      obtain ⟨_,_,eq,hx,hz⟩ := h
      cases eq
      rw [field] at hf
      obtain ⟨hn,hv⟩ := ih hz hf
      rw [findLast]
      cases e : findLast key xs with
      | some a => exact ⟨(by intro bad; cases bad), fun _ g => by cases g; exact hv _ e⟩
      | none =>
        specialize hn e
        by_cases he : k = key
        · simp [he] at hn ⊢; subst out; exact hx
        · simp [he] at hn ⊢; exact hn
end Wire
