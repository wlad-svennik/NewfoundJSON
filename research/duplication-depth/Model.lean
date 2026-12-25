import Accounting
/- The cost semantics is at the labelled, closure-converted AST boundary.
   Node payloads count integer bits. Function and field names are interned.
   History symbols are positive for uses and negative for iterator positions.
   Zero marks the split between testing an item and retaining it. -/
namespace Depth
abbrev H := List Int
inductive K where
  | scalar | lam | obj | arr | map | part | cond | merge | test | filter | select | fold | reducer
  deriving DecidableEq, Repr
structure T where
  k : K
  site : Nat
  h : H
  w : Nat := 0  -- array width, reserved code units of a lambda, or scalar mark
  deriving DecidableEq, Repr
abbrev Port := List T
/-- On a scalar, w records whether the integer can depend on a fresh
    additive result. Copying preserves this mark even as the rank changes. -/
def scalar (r mark : Nat) : T := ⟨.scalar, 0, List.replicate r 0, mark⟩
def sc (r : Nat) : T := scalar r 0
def fresh (r : Nat) : T := scalar r 1
@[simp] theorem scalar_len (r mark) : (scalar r mark).h.length = r := by simp [scalar]
@[simp] theorem fresh_len (r) : (fresh r).h.length = r := scalar_len _ _
@[simp] theorem scalar_pad (r mark) : (scalar r mark).k = K.scalar := rfl
@[simp] theorem sc_len (r) : (sc r).h.length = r := by simp [sc]
def T.atH (t : T) (h : H) := {t with h := if t.k = K.scalar then List.replicate h.length 0 else h}
def T.up (t : T) (j : Int) := t.atH (j :: t.h)
@[simp] theorem T.atH_len (t : T) (h) : (t.atH h).h.length = h.length := by
  simp [T.atH]; split <;> simp
@[simp] theorem T.up_len (t : T) (j) : (t.up j).h.length = t.h.length + 1 := by simp [T.up]
def T.pad (t : T) := if t.k = .lam then t.w else 0
def T.part (t : T) := {t with k := K.part, w := 0}
def T.reducer (t : T) := {t with k := K.reducer, w := 0}
def T.select (t : T) := {t with k := K.select, w := 0}
-- Predicate results occupy a separate row, never a result element.
def T.mask (t : T) (w : Nat) := {t with k := K.filter, w := w}
def T.array (t : T) (w : Nat) := {t with k := K.arr, w := w}
def T.cb (a g : T) (i : Nat) := if 1 < a.w then g.up (-(i:Int)-1) else g
-- One fresh pair per step, paid for by the partial Fold node.
def T.args (t f : T) (i : Nat) := (t.cb f i).array 2

/-- Values are nodes whose entire field forest consists of values. A port
    annotation on an application is a source site and its current history.
    None of the execution rules consult the analysis table. -/
inductive E where
  | hole (x : Nat)
  | nil
  | pair (key : Nat) (v vs : E)
  | node (t : T) (bits : Nat) (fields : E)
  | app (i j : Nat) (h : H) (f a : E)
  | invoke (x y : T) (u v : E)
  | screen (mask : T) (tests out : E)
  | arith (i j : Nat) (h : H) (a b : E)
  deriving Repr

def E.label (h : H) : E → E
  | .hole x => .hole x
  | .nil => .nil
  | .pair i u v => .pair i (u.label h) (v.label h)
  | .node t b fs => .node (t.atH h) b (fs.label h)
  | .app i j _ f a => .app i j h (f.label h) (a.label h)
  | .invoke x y a b => .invoke x y (a.label h) (b.label h)
  | .screen t a b => .screen (t.atH h) (a.label h) (b.label h)
  | .arith i j _ a b => .arith i j h (a.label h) (b.label h)

def E.copy (j : Int) : E → E
  | .pair k u v => .pair k (u.copy j) (v.copy j)
  | .node t b fs => .node (t.up j) b (fs.copy j)
  | t => t

def E.data : E → Bool
  | .nil => true
  | .pair _ a b => a.data && b.data
  | .node _ _ fs => fs.data
  | _ => false

def E.keys : E → List Nat
  | .pair i _ r => i :: r.keys
  | _ => []

def E.units : E → Nat
  | .hole _ | .nil => 0
  | .pair _ x y => x.units + y.units
  | .node t b fs => 1 + t.pad + b + fs.units
  | .screen _ x y | .invoke _ _ x y | .app _ _ _ x y | .arith _ _ _ x y => 1 + x.units + y.units

inductive Pat where
  | bind (uses : List Nat)
  | tuple (w : Nat) (ps : Pat)
  | endp
  | next (i : Nat) (p ps : Pat)
  deriving Repr

structure Code where
  pat : Pat
  body : E
  out : Nat
  deriving Repr
abbrev Program := Nat → Code

/-- A sparse post-fixed point. The actual finite representation is supplied
    in Replay. Child slots of a closure are occurrence sites, including the
    slots into which the current invocation binds the argument. -/
structure C where
  n : Nat
  d : Nat
  keys : List Nat
  res : Nat → H → Port
  kid : T → Nat → Port
  ret : T → T → Port
  calls : List (T × T)
  copies : List (T × Int)
  merges : List (T × T)
  -- Free slots are separate from formal slots. Only the former travel.
  captures : Nat → List Nat

def C.allowed (c : C) (t : T) (i : Nat) : Bool :=
  decide (i ∈ c.keys) && (t.k != .lam || decide (i ∈ c.captures t.site))

abbrev C.sub (a b : Port) := ∀ t ∈ a, t ∈ b
abbrev C.link (c : C) (f a : T) (p : Port) :=
  (f,a) ∈ c.calls ∧ C.sub (c.ret f a) p

inductive Target where
  | one (p : Port)
  | row (t : T)
abbrev Env := Option T

def fits (c : C) (t : T) (xs : E) : Prop :=
  t.h.length ≤ c.d ∧ (t.k = .arr → t.w ≤ c.n ∧ xs.keys = List.range t.w)
instance (c t xs) : Decidable (fits c t xs) := by unfold fits; infer_instance

abbrev applies (c : C) (i j : Nat) (h : H) (p : Port) :=
  ∀ f ∈ c.res i h, ∀ a ∈ c.res j h, c.link f a p
def numTag (h : H) (a b : T) :=
  scalar (max h.length (max a.h.length b.h.length)) (max a.w b.w)
abbrev Factor (a b : T) := a.w = 0 ∨ b.w = 0
abbrev numbers (c : C) (i j : Nat) (h : H) (p : Port) :=
  h.length ≤ c.d ∧
  ∀ f ∈ c.res i h, ∀ a ∈ c.res j h, Factor f a ∧ numTag h f a ∈ p

/-- Static check of the skeleton, before any holes have been filled. -/
def valid (c : C) (g : Env) : E → Target → Bool
  | .hole i, .one p => match g with
    | none => false
    | some f => decide (C.sub (c.kid f i) p)
  | .nil, .row _ => true
  | .pair i u r, .row t =>
    (c.allowed t i && valid c g u (.one (c.kid t i))) && valid c g r (.row t)
  | .node t _ fs, .one p =>
    (decide (t ∈ p) && decide (fits c t fs)) && valid c g fs (.row t)
  | .app i j h a b, .one p =>
    (decide (applies c i j h p) && valid c g a (.one (c.res i h))) && valid c g b (.one (c.res j h))
  | .invoke x y a b, .one p =>
    (decide (c.link x y p) && valid c g a (.one [x])) && valid c g b (.one [y])
  | .screen t tests out, .one p =>
    (decide (t.h.length ≤ c.d) && valid c g tests (.row t)) && valid c g out (.one p)
  | .arith i j h a b, .one p =>
    (decide (numbers c i j h p) && valid c g a (.one (c.res i h))) && valid c g b (.one (c.res j h))
  | _, _ => false

abbrev Good (c : C) (e : E) (r : Target) := valid c none e r = true
abbrev Has (c : C) (e : E) (p : Port) := Good c e (.one p)
abbrev Row (c : C) (e : E) (t : T) := Good c e (.row t)
abbrev val (t : T) (b : Nat) (xs : E) : E := .node t b xs

@[simp] theorem node_ok {c g t b fs p} :
    valid c g (.node t b fs) (.one p) = true ↔
    (t ∈ p ∧ fits c t fs) ∧ valid c g fs (.row t) = true := by simp [valid]

@[simp] theorem pair_ok {c g i u r t} :
    valid c g (.pair i u r) (.row t) = true ↔
    (c.allowed t i = true ∧ valid c g u (.one (c.kid t i)) = true) ∧
      valid c g r (.row t) = true := by simp [valid]

theorem widen {c e p q} (h : Has c e p) (s : C.sub p q) : Has c e q := by
  induction e <;> simp [Has, Good, valid, applies, numbers, C.link, C.sub] at *
  · exact ⟨⟨s _ h.1.1,h.1.2⟩,h.2⟩
  · exact ⟨⟨fun f hf a ha => ⟨(h.1.1 f hf a ha).1, fun t ht => s t ((h.1.1 f hf a ha).2 t ht)⟩, h.1.2⟩, h.2⟩
  · exact ⟨⟨⟨h.1.1.1,fun t ht => s _ (h.1.1.2 t ht)⟩,h.1.2⟩,h.2⟩
  · exact ⟨h.1,by apply_assumption; exact h.2⟩
  · exact ⟨⟨⟨h.1.1.1,fun f hf a ha => (h.1.1.2 f hf a ha).imp_right (s _)⟩, h.1.2⟩, h.2⟩

def W (c : C) (i : Nat) := (c.n+1) * Duplication.weight c.n c.d i

def μ (c : C) : E → Nat
  | .hole _ | .nil => 0
  | .pair _ x y => μ c x + μ c y
  | .node t b fs => (1 + t.pad + b) * W c t.h.length + μ c fs
  | .screen _ x y | .invoke _ _ x y | .app _ _ _ x y | .arith _ _ _ x y => 1 + μ c x + μ c y

theorem Wpos (c : C) (i : Nat) : c.n+1 ≤ W c i :=
  Nat.le_trans (by simp : c.n+1 ≤ (c.n+1) * 1) (Nat.mul_le_mul_left _ (Duplication.positive _ _ _))

theorem Wanti (c : C) {i j} (h : i ≤ j) : W c j ≤ W c i :=
  Nat.mul_le_mul_left _ (Duplication.antitone h _ _)

theorem units_le (c : C) (e : E) : e.units ≤ μ c e := by
  induction e <;> simp only [E.units, μ] <;> try omega
  case node t b fs ih =>
    have h := Nat.mul_le_mul_left (1+t.pad+b) (show 1 ≤ W c t.h.length by have := Wpos c t.h.length; omega)
    omega

theorem label_le (c : C) (h : H) (e : E) : μ c (e.label h) ≤ e.units * W c h.length := by
  have := Wpos c h.length
  induction e <;> simp only [E.units, E.label, μ, T.atH_len, Nat.add_mul, Nat.one_mul, Nat.zero_mul] <;> try omega
  case node t b fs ih =>
    have eq : (t.atH h).pad = t.pad := rfl
    rw [eq]; omega

end Depth
