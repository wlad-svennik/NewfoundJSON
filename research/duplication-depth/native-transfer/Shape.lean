import Tokens
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
structure Layout where
  light : Bool
  prog : Depth.Program
  cap : Nat
  key : String → Nat
  pos : ∀ k, key k ≠ 0

noncomputable def chunk (L : Layout) := L.cap + floatLimit + 10
theorem floorChunk (L : Layout) : L.cap+floatLimit+10 ≤ chunk L := Nat.le_refl _
abbrev Local := String → E
def shadow (xs : List String) (ρ : Local) : Local := fun x =>
  if x ∈ xs then .v x else ρ x
def cat (s : String) : K :=
  if s = "Map" then .map else if s = "Fold" then .fold else if s = "Filter" then .filter else if s = "If" then .cond else if s = "Merge" then .merge else .test

-- Patterns number siblings consecutively, resetting on entry to a tuple.
mutual
inductive Patt : P → Pattern → Prop where
  | hi : Patt (.hi x) (.name x)
  | lo : Patt (.lo x) (.name x)
  | tuple : Spine p 0 n ps → Patt p (.tuple n ps)
inductive Spine : P → Nat → Nat → Pattern → Prop where
  | nil : Spine .nil i 0 .endp
  | cons : Patt p a → Spine q (i+1) n b → Spine (.cons p q) i (n+1) (.next i a b)
end

theorem patNames {p a} (h : Patt p a) : names p = a.names := by
  induction h using Patt.rec (motive_2 := fun p _ _ a _ => names p = a.names) <;>
    simp [names,Pattern.names, *]

inductive Mode where
  | tm
  | items (i : Nat)
  | fields (fb : Fallback)

def binary (op : String) (x y : E) := E.ap (.fn op) (arr [x,y])
abbrev Bin (op : String) := op ∈ ["+","-","*","/","==","!="]
abbrev Builtin (L : Layout) (op : String) :=
  (L.light = true ∧ (op = "+" ∨ op = "-")) ∨ op ∈ ["If","And","Or","Map","Fold","Filter","Merge","Not","LT","GT","LE","GE"]
def code (p : Pattern) (b : Expr) : Code := ⟨p.bind b.uses,b.skeleton,b.site⟩
/-- Syntactic alignment. The code equation identifies the lambda at its site.
    The substitution is explicit at each occurrence, including under binders. -/
inductive Shape (L : Layout) : Local → Mode → Expr → E → Prop where
  | var : String.utf8ByteSize x ≤ L.cap → Shape L ρ .tm (.var i x) (ρ x)
  | atom : width (.lit k s) ≤ L.cap → Shape L ρ .tm (.atom i bits) (.lit k s)
  | prim : Builtin L op → Shape L ρ .tm (.prim i (cat op)) (.fn op)
  | lam : Patt p q → (names p).Nodup → (L.prog i = code q b ∧ q.size+b.size ≤ L.cap ∧ patternWidth p ≤ L.cap) →
      Shape L (shadow (names p) ρ) .tm b r →
      Shape L ρ .tm (.lam i q b) (.lam p r)
  | app : Shape L ρ .tm a x → Shape L ρ .tm b y →
      Shape L ρ .tm (.app i a b) (.ap x y)
  | bin : Bin op → Shape L ρ .tm a x → Shape L ρ .tm b y →
      Shape L ρ .tm (.arith i a b) (binary op x y)
  | neg : Shape L ρ .tm a x → Shape L ρ .tm (.arith i a (.atom j 0)) (.ap (.fn "neg") x)
  | array : Shape L ρ (.items 0) xs (arr vs) → Shape L ρ .tm (.array i w xs) (arr vs)
  | obj : Shape L ρ (.fields fb) xs (fields vs) → Shape L ρ .tm (.obj i xs) (table vs fb)
  | nil : Shape L ρ (.items i) .nil .nil
  | item : Shape L ρ .tm a x → Shape L ρ (.items (i+1)) b xs →
      Shape L ρ (.items i) (.cell i a b) (.cell none x xs)
  | empty : Shape L ρ (.fields none) .nil .nil
  | fallback : Shape L ρ .tm a (.lam p b) →
      Shape L ρ (.fields (some (p,b))) (.cell 0 a .nil) .nil
  | field : String.utf8ByteSize k ≤ L.cap → Shape L ρ .tm a x → Shape L ρ (.fields fb) b xs →
      Shape L ρ (.fields fb) (.cell (L.key k) a b) (.cell (some k) x xs)

def subFb (d : Dict) (fb : Fallback) : Fallback :=
  fb.map fun (p,b) => (p,replace (hide (names p) d) b)
def subMode (d : Dict) : Mode → Mode
  | .fields fb => .fields (subFb d fb)
  | m => m

@[simp] theorem subArr (d xs) : replace d (arr xs) = arr (xs.map (replace d)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (E.cell none (replace d x)) ih
def subFields (d : Dict) (xs : Fields) : Fields := xs.map fun (k,v) => (k,replace d v)
@[simp] theorem subFields_eq (d xs) : replace d (fields xs) = fields (subFields d xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (E.cell (some x.1) (replace d x.2)) ih
theorem subTable (d xs fb) : replace d (table xs fb) = table (subFields d xs) (subFb d fb) := by
  cases fb <;> simp [table,subFb,replace]

abbrev Stable (x : E) := ∀ d, replace d x = x
def Sub (ρ σ : Local) (d : Dict) (u : Uses) :=
  ∀ x i, (x,i) ∈ u → ∀ a, (∀ y, y = x → a y = d y) → replace a (ρ x) = σ x
theorem Sub.left {ρ σ d u v} (h : Sub ρ σ d (u ++ v)) : Sub ρ σ d u :=
  fun x i hi => h x i (List.mem_append_left _ hi)
theorem Sub.right {ρ σ d u v} (h : Sub ρ σ d (u ++ v)) : Sub ρ σ d v :=
  fun x i hi => h x i (List.mem_append_right _ hi)

theorem Shape.sub {L ρ m e x} (s : Shape L ρ m e x) {σ d} (h : Sub ρ σ d e.uses) :
    Shape L σ (subMode d m) e (replace d x) := by
  induction s generalizing σ d with
  | var ok => rw [h _ _ (.head _) d (by simp)]; exact .var ok
  | atom ok => exact .atom ok
  | prim ok => exact .prim ok
  | @lam p q i b ρ r hp nd hc hs ih =>
    rw [replace]
    refine Shape.lam hp nd hc (ih (d := hide (names p) d) ?_)
    intro z j hj a eq
    by_cases hz : z ∈ names p
    · simp [shadow,hz,replace,eq _ rfl,hide]
    · simp only [shadow,hz,if_false]
      apply h z j _ a
      · intro y hy; subst y; simpa [hide,hz] using eq z rfl
      · simp [Expr.uses,Depth.minusNames,← patNames hp,hj,hz]
  | app _ _ ia ib => exact .app (ia h.left) (ib h.right)
  | bin op _ _ ia ib => exact .bin op (ia h.left) (ib h.right)
  | neg _ ih => exact .neg (ih h.left)
  | array _ ih =>
    rw [subArr]
    exact .array (by simpa using ih h)
  | obj _ ih =>
    rw [subTable]
    exact .obj (by simpa using ih h)
  | nil => exact .nil
  | item _ _ ia ib => exact .item (ia h.left) (ib h.right)
  | empty => exact .empty
  | fallback _ ih => exact .fallback (ih h.left)
  | field sz _ _ ia ib => exact .field sz (ia h.left) (ib h.right)
end Carry
