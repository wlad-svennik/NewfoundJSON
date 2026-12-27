/-
NewfoundJSON • Strong normalisation
Checked with Lean 4.19.0 and Std. Run `lean NewfoundJSON.lean`.

Main results in the namespace NewfoundJSON.Language
  strong_normalisation     — any derivation of Level gives accessibility
  checked_normalisation    — the executable level check suffices
  no_infinite_reduction    — no infinite chain under Reduce

Raw terms use de Bruijn indices to identify binders. The Level judgement
assigns signed integers to their occurrences. The proof defines a larger
auxiliary reduction Step, proves it strongly normalising by reducibility,
then simulates each Language.Reduce contraction by a nonempty Step path.

Object keys and scalar payloads are abstracted away. Lookup may choose any
field. A table and its fallback abstraction are encoded together as a pair.
Reductions can occur under binders, in arguments and in either branch.
A bad call can be stuck. The theorem has no fuel or evaluation-order
hypothesis. Parsing and the Python implementation are outside the proof.
-/
import Std

namespace NewfoundJSON

/-- An array pattern is a spine of cons ending in nil. Leaves bind
variables in left-to-right order. Nested patterns use the same syntax. -/
inductive Pat where
  | high | low | nil
  | cons : Pat → Pat → Pat

def Pat.arity : Pat → Nat
  | .high | .low => 1
  | .nil => 0
  | .cons p q => p.arity + q.arity

inductive K where
  | atom   -- arbitrary scalar
  | nil    -- empty array
  | map    -- curried Map
  | filter -- curried Filter
  | fold   -- curried left fold
  | prim   -- scalar-valued primitive
  | keys   -- field names are erased, result is closed data
  | pick   -- choose from the argument, e.g. If
  | merge

inductive U where
  | obj    -- lookup table with a collection of potential field values
  | mapper -- partially applied Map
  | folder -- partially applied Fold

inductive B where
  | app | pair

inductive Tm where
  | var : Nat → Tm
  | con : K → Tm
  | lam : Pat → Tm → Tm
  | one : U → Tm → Tm
  | two : B → Tm → Tm → Tm

open Tm Pat
abbrev app := two .app
abbrev pair := two .pair
abbrev obj := one .obj
abbrev mapper := one .mapper
abbrev folder := one .folder

/- Parallel, capture-avoiding substitution. -/
def push {α : Type} (a : α) (f : Nat → α) : Nat → α
  | 0 => a
  | n+1 => f n

def up (ρ : Nat → Nat) := push 0 (fun i => ρ i + 1)

def ups : Nat → (Nat → Nat) → Nat → Nat
  | 0, ρ => ρ
  | k+1, ρ => up (ups k ρ)

def ren (ρ : Nat → Nat) : Tm → Tm
  | var i => var (ρ i)
  | con c => con c
  | lam m t => lam m (ren (ups m.arity ρ) t)
  | one u t => one u (ren ρ t)
  | two op t s => two op (ren ρ t) (ren ρ s)

def liftS (σ : Nat → Tm) : Nat → Tm :=
  push (var 0) (fun i => ren Nat.succ (σ i))

def lifts : Nat → (Nat → Tm) → Nat → Tm
  | 0, σ => σ
  | k+1, σ => liftS (lifts k σ)

def sub (σ : Nat → Tm) : Tm → Tm
  | var i => σ i
  | con c => con c
  | lam m t => lam m (sub (lifts m.arity σ) t)
  | one u t => one u (sub σ t)
  | two op t s => two op (sub σ t) (sub σ s)

def put (xs : List Tm) (σ : Nat → Tm) : Nat → Tm :=
  xs.foldr push σ

theorem put_append (xs ys : List Tm) (σ) :
    put (xs ++ ys) σ = put xs (put ys σ) := by simp [put]

def inst (b : Tm) (xs : List Tm) := sub (put xs var) b

theorem sub_id (t : Tm) : sub var t = t := by
  have h : ∀ n, lifts n var = var := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [lifts, ih]
      funext i
      cases i <;> rfl
  induction t <;> simp [sub, h, *]

theorem ups_comp (n) (ρ τ : Nat → Nat) :
    (fun i => ups n ρ (ups n τ i)) = ups n (fun i => ρ (τ i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (congrFun ih i)

theorem ren_ren (t : Tm) (ρ τ : Nat → Nat) :
    ren ρ (ren τ t) = ren (fun i => ρ (τ i)) t := by
  induction t generalizing ρ τ <;> simp [ren, *, ups_comp]

theorem lifts_ren (n) (ρ : Nat → Nat) (σ : Nat → Tm) :
    (fun i => ren (ups n ρ) (lifts n σ i)) = lifts n (fun i => ren ρ (σ i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change ren (up (ups n ρ)) (ren Nat.succ (lifts n σ i)) =
        ren Nat.succ (lifts n (fun j => ren ρ (σ j)) i)
      rw [← ih, ren_ren]
      dsimp only
      rw [ren_ren]; rfl

theorem ren_sub (t : Tm) (ρ : Nat → Nat) (σ : Nat → Tm) :
    ren ρ (sub σ t) = sub (fun i => ren ρ (σ i)) t := by
  induction t generalizing ρ σ <;> simp [ren, sub, *, lifts_ren]

theorem lifts_up (n) (σ : Nat → Tm) (ρ : Nat → Nat) :
    (fun i => lifts n σ (ups n ρ i)) = lifts n (fun i => σ (ρ i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrArg (ren Nat.succ) (congrFun ih i)

theorem sub_ren (t : Tm) (σ : Nat → Tm) (ρ : Nat → Nat) :
    sub σ (ren ρ t) = sub (fun i => σ (ρ i)) t := by
  induction t generalizing σ ρ <;> simp [ren, sub, *, lifts_up]

theorem lifts_sub (n) (σ τ : Nat → Tm) :
    (fun i => sub (lifts n σ) (lifts n τ i)) = lifts n (fun i => sub σ (τ i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change sub (liftS (lifts n σ)) (ren Nat.succ (lifts n τ i)) =
        ren Nat.succ (lifts n (fun j => sub σ (τ j)) i)
      rw [← ih, sub_ren]
      dsimp only
      rw [ren_sub]; rfl

theorem sub_sub (t : Tm) (σ τ : Nat → Tm) :
    sub σ (sub τ t) = sub (fun i => sub σ (τ i)) t := by
  induction t generalizing σ τ <;> simp [sub, *, lifts_sub]

theorem put_lifts (xs : List Tm) (σ) :
    (fun i => sub (put xs var) (lifts xs.length σ i)) = put xs σ := by
  induction xs with
  | nil => exact funext fun _ => sub_id _
  | cons x xs ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change sub (push x (put xs var)) (ren Nat.succ (lifts xs.length σ i)) = put xs σ i
      rw [sub_ren]
      exact congrFun ih i

theorem inst_lift (b : Tm) (xs : List Tm) (σ) :
    inst (sub (lifts xs.length σ) b) xs = sub (put xs σ) b := by
  unfold inst
  rw [sub_sub, put_lifts]

theorem sub_put (σ) (xs : List Tm) :
    (fun i => sub σ (put xs var i)) = put (xs.map (sub σ)) σ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun ih i

theorem sub_inst (b : Tm) (xs : List Tm) (σ) :
    sub σ (inst b xs) = inst (sub (lifts xs.length σ) b) (xs.map (sub σ)) := by
  rw [← List.length_map (f := sub σ) (as := xs), inst_lift]
  unfold inst
  rw [sub_sub, sub_put]

/- Low binders can copy only closed, function-free data. -/
inductive Data : Tm → Prop where
  | atom : Data (con .atom)
  | nil : Data (con .nil)
  | pair : Data x → Data y → Data (pair x y)
  | obj : Data t → Data (obj t)

inductive Matches : Pat → Tm → List Tm → Prop where
  | high : Matches .high a [a]
  | low : Data a → Matches .low a [a]
  | nil : Matches .nil (con .nil) []
  | cons : Matches p x xs → Matches q y ys →
      Matches (.cons p q) (pair x y) (xs ++ ys)

theorem Matches.length {p a xs} (h : Matches p a xs) : xs.length = p.arity := by
  induction h <;> simp [Pat.arity, *]

theorem witness (p : Pat) : ∃ a xs, Data a ∧ Matches p a xs := by
  induction p with
  | high => exact ⟨_, _, .atom, .high⟩
  | low => exact ⟨_, _, .atom, .low .atom⟩
  | nil => exact ⟨_, _, .nil, .nil⟩
  | cons p q ih ig =>
    obtain ⟨_, _, dx, hx⟩ := ih
    obtain ⟨_, _, dy, hy⟩ := ig
    exact ⟨_, _, .pair dx dy, .cons hx hy⟩

theorem Data.sub_eq {a} (ha : Data a) (σ) : sub σ a = a := by
  induction ha <;> simp [sub, pair, obj, *]

theorem Matches.subst {p a xs} (h : Matches p a xs) (σ) :
    Matches p (sub σ a) (xs.map (sub σ)) := by
  induction h with
  | high => exact .high
  | low d => simp only [List.map, d.sub_eq]; exact .low d
  | nil => exact .nil
  | cons _ _ ih ig => rw [List.map_append]; exact .cons ih ig

/--
An eager, key-erased deep merge. At one level a result can reuse a value,
select items out of either input spine and reassemble a finite field list.
Descending from two objects into their fields lowers the level. This
deliberately leaves key collisions, field order and the winning side
unconstrained. It has no rule for applying a stored function.
-/
inductive Mix : Tm → Tm → Tm → Prop where
  | left : Mix a b a
  | right : Mix a b b
  | nil : Mix a b (con .nil)
  | lhead : Mix x b z → Mix (pair x xs) b z
  | ltail : Mix xs b z → Mix (pair x xs) b z
  | rhead : Mix a x z → Mix a (pair x xs) z
  | rtail : Mix a xs z → Mix a (pair x xs) z
  | pack : Mix a b z → Mix a b zs → Mix a b (pair z zs)
  | inside : Mix a b z → Mix (obj a) (obj b) (obj z)
  -- Iterated overwrites can merge intermediate answers, e.g. duplicate keys.
  | combine : Mix a b x → Mix a b y → Mix x y z → Mix a b z

theorem Mix.subst {a b z} (h : Mix a b z) (σ) :
    Mix (sub σ a) (sub σ b) (sub σ z) := by
  induction h with
  | left => exact .left
  | right => exact .right
  | nil => exact .nil
  | lhead _ ih => exact .lhead ih
  | ltail _ ih => exact .ltail ih
  | rhead _ ih => exact .rhead ih
  | rtail _ ih => exact .rtail ih
  | pack _ _ i j => exact .pack i j
  | inside _ ih => exact .inside ih
  | combine _ _ _ i j k => exact .combine i j k

def Language.array (xs : List Tm) : Tm := xs.foldr pair (con .nil)

/-- Unroll a left fold in source order. Both entries of the tuple and the
    new accumulator have the same level. No data-only cast is involved. -/
def foldTerm (f a : Tm) : List Tm → Tm
  | [] => a
  | x :: xs => foldTerm f (app f (Language.array [a,x])) xs

theorem sub_array (σ xs) :
    sub σ (Language.array xs) = Language.array (xs.map (sub σ)) := by
  induction xs <;> simp_all [Language.array, sub, pair]

theorem sub_foldTerm (σ f a xs) :
    sub σ (foldTerm f a xs) = foldTerm (sub σ f) (sub σ a) (xs.map (sub σ)) := by
  induction xs generalizing a <;> simp [foldTerm, *, sub, app, sub_array]

/--
The compatible closure, including reduction under abstractions. The two
projections are deliberate extra steps. They allow arbitrary component
selection and make the proof independent of which keys or indices are used.
The syntax permits a scalar primitive to return an atom, or a selector
to expose its argument. Reduction can then expose any component.
-/
inductive Step : Tm → Tm → Prop where
  | body : Step b b' → Step (lam m b) (lam m b')
  | arg : Step t t' → Step (one u t) (one u t')
  | left : Step t t' → Step (two op t s) (two op t' s)
  | right : Step s s' → Step (two op t s) (two op t s')
  | beta : Matches m a xs → Step (app (lam m b) a) (inst b xs)
  | fst : Step (pair x y) x
  | snd : Step (pair x y) y
  | lookup : Step (app (obj x) k) x
  | scalar : Step (app (con .prim) a) (con .atom)
  | keys : Data z → Step (app (con .keys) a) z
  | pick : Step (app (con .pick) a) a
  | curryFold : Step (app (con .fold) f) (folder f)
  | fold : Step (app (folder f) (Language.array [a,Language.array xs])) (foldTerm f a xs)
  | curryMap : Step (app (con .map) f) (mapper f)
  | curryFilter : Step (app (con .filter) f) (mapper f)
  | keep : Step (app (mapper f) (pair x xs)) (pair x (app (mapper f) xs))
  | drop : Step (app (mapper f) (pair x xs)) (app (mapper f) xs)
  | mapNil : Step (app (mapper f) (con .nil)) (con .nil)
  | mapCons : Step (app (mapper f) (pair x xs))
      (pair (app f x) (app (mapper f) xs))
  | merge : Mix a b z → Step (app (con .merge) (pair a b)) z

theorem Step.subst {t u} (h : Step t u) (σ) : Step (sub σ t) (sub σ u) := by
  induction h generalizing σ with
  | body _ ih => exact .body (ih _)
  | arg _ ih => exact .arg (ih _)
  | left _ ih => exact .left (ih _)
  | right _ ih => exact .right (ih _)
  | beta h =>
    rw [sub_inst, h.length]
    exact .beta (h.subst σ)
  | fst => exact .fst
  | snd => exact .snd
  | lookup => exact .lookup
  | scalar => exact .scalar
  | keys h => rw [h.sub_eq]; exact .keys h
  | pick => exact .pick
  | curryFold => exact .curryFold
  | fold =>
    simp only [app,folder,sub,sub_array,List.map_cons,List.map_nil,sub_foldTerm]
    exact .fold
  | curryMap => exact .curryMap
  | curryFilter => exact .curryFilter
  | keep => exact .keep
  | drop => exact .drop
  | mapNil => exact .mapNil
  | mapCons => exact .mapCons
  | merge m => exact .merge (m.subst σ)

/- Strong normalisation is accessibility for the converse of one step. -/
abbrev SN (t : Tm) := Acc (fun u v => Step v u) t

theorem SN.next {t u} (h : SN t) (s : Step t u) : SN u := h.inv s

theorem SN.ind {P : (x : Tm) → SN x → Prop} {t} (h : SN t)
    (go : ∀ x, (sx : SN x) → (∀ y, (s : Step x y) → P y (sx.next s)) → P x sx) : P t h := by
  induction h with
  | intro x h ih => exact go x (.intro x h) ih

theorem sn_reflect {t} (σ) (h : SN (sub σ t)) : SN t := by
  generalize he : sub σ t = s at h
  induction h using SN.ind generalizing t with
  | go x _ ih =>
    subst x
    exact .intro _ (fun y step => ih _ (step.subst σ) rfl)

/--
Reducibility at natural height n above an arbitrary lower bound.
The bound is *derived* for each program later. No depth limit is assumed.
-/
def Red : Nat → Tm → Prop
  | 0, t => SN t
  | n+1, t => SN t ∧ ∀ a, Red n a → Red n (app t a)

theorem Red.sn {n t} (h : Red n t) : SN t := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem Red.apply {n f x} (hf : Red (n+1) f) (hx : Red n x) :
    Red n (app f x) := hf.2 x hx

theorem Red.next {n t u} (h : Red n t) (s : Step t u) : Red n u := by
  induction n generalizing t u with
  | zero => exact SN.next h s
  | succ n ih =>
    exact ⟨h.sn.next s, fun x hx => ih (h.apply hx) (.left s)⟩

/-- A neutral head cannot itself trigger a new contraction upon application. -/
def Neutral : Tm → Prop
  | var _ | con .atom | con .nil | two .app _ _ | two .pair _ _ => True
  | _ => False

theorem neutral_step {t a z} (ht : Neutral t) (s : Step (app t a) z) :
    (∃ u, Step t u ∧ z = app u a) ∨ (∃ u, Step a u ∧ z = app t u) := by
  cases s with
  | left h => exact .inl ⟨_, h, rfl⟩
  | right h => exact .inr ⟨_, h, rfl⟩
  | _ => cases ht

/-- Saturation. Induction on height handles the function result. The
second induction handles steps in an argument before the head moves. -/
theorem neutral {n t} (ht : Neutral t) (h : ∀ u, Step t u → Red n u) :
    Red n t := by
  have sn : SN t := .intro _ (fun u s => (h u s).sn)
  induction n generalizing t with
  | zero => exact sn
  | succ n ih =>
    refine ⟨sn, ?_⟩
    intro a ha
    have sa := ha.sn
    induction sa using SN.ind with
    | go a _ recA =>
      have all : ∀ z, Step (app t a) z → Red n z := by
        intro z s
        rcases neutral_step ht s with ⟨u, su, rfl⟩ | ⟨u, su, rfl⟩
        · exact (h u su).apply ha
        · exact recA u su (ha.next su)
      exact ih (t := app t a) trivial all (.intro _ (fun u s => (all u s).sn))

theorem red_var (n i) : Red n (var i) :=
  neutral trivial (by intro u s; cases s)
theorem red_atom (n) : Red n (con .atom) :=
  neutral trivial (by intro u s; cases s)
theorem red_nil (n) : Red n (con .nil) :=
  neutral trivial (by intro u s; cases s)

theorem sn_lam {b} (m) (s : SN b) : SN (lam m b) := by
  induction s using SN.ind with
  | go b _ ih =>
    constructor
    intro u h
    cases h with
    | body r => exact ih _ r

theorem sn_one {t} (tag) (s : SN t) : SN (one tag t) := by
  induction s using SN.ind with
  | go t _ ih =>
    constructor
    intro u h
    cases h with
    | arg r => exact ih _ r

theorem sn_con (c) : SN (con c) := .intro _ (by intro u h; cases h)

/-- Expansion at a lambda redex, with reductions in both children allowed. -/
theorem red_beta {m b a n} (sb : SN b) (ha : Red n a)
    (good : ∀ x xs, Red n x → Matches m x xs → Red n (inst b xs)) :
    Red n (app (lam m b) a) := by
  induction sb using SN.ind generalizing a with
  | go b _ ib =>
    have sa := ha.sn
    induction sa using SN.ind with
    | go a _ ia =>
      refine neutral trivial ?_
      intro z s
      cases s with
      | left r =>
        cases r with
        | body e =>
          exact ib _ e ha (fun x xs hx ok => (good x xs hx ok).next (e.subst _))
      | right r => exact ia _ r (ha.next r)
      | beta ok => exact good a _ ha ok

theorem red_pair {n x y} (hx : Red n x) (hy : Red n y) : Red n (pair x y) := by
  have sx := hx.sn
  induction sx using SN.ind generalizing y with
  | go x _ ix =>
    have sy := hy.sn
    induction sy using SN.ind with
    | go y _ iy =>
      refine neutral trivial ?_
      intro z s
      cases s with
      | left r => exact ix _ r (hx.next r) hy
      | right r => exact iy _ r (hy.next r)
      | fst => exact hx
      | snd => exact hy

theorem red_obj {n t} (ht : Red n t) : Red (n+1) (obj t) := by
  refine ⟨sn_one _ ht.sn, ?_⟩
  have st := ht.sn
  induction st using SN.ind with
  | go t _ it =>
    intro a ha
    have sa := ha.sn
    induction sa using SN.ind with
    | go a _ ia =>
      refine neutral trivial ?_
      intro z s
      cases s with
      | left r =>
        cases r with
        | arg e => exact it _ e (ht.next e) _ ha
      | right r => exact ia _ r (ha.next r)
      | lookup => exact ht

/-- The reason low variables can appear at *any* level. -/
theorem Data.red {t} (h : Data t) (n) : Red n t := by
  induction h generalizing n with
  | atom => exact red_atom _
  | nil => exact red_nil _
  | pair _ _ ix iy => exact red_pair (ix _) (iy _)
  | obj _ ih =>
    cases n with
    | zero => exact sn_one _ (ih 0).sn
    | succ n => exact red_obj (ih n)

theorem red_lam {m b n}
    (good : ∀ x xs, Red n x → Matches m x xs → Red n (inst b xs)) :
    Red (n+1) (lam m b) := by
  obtain ⟨x, xs, dx, matchX⟩ := witness m
  have sb : SN b := sn_reflect (put xs var) (good x xs (dx.red _) matchX).sn
  exact ⟨sn_lam m sb, fun _ ha => red_beta sb ha good⟩

/-- Map preserves the level of its function argument. In the cons case
the recursive call on the tail is justified by the extra snd step. -/
theorem red_mapper {n f} (hf : Red n f) : Red n (mapper f) := by
  cases n with
  | zero => exact sn_one _ hf.sn
  | succ n =>
    refine ⟨sn_one _ hf.sn, ?_⟩
    have sf := hf.sn
    induction sf using SN.ind with
    | go f _ ihf =>
      intro a ha
      have sa := ha.sn
      induction sa using SN.ind with
      | go a _ ia =>
        refine neutral trivial ?_
        intro z s
        cases s with
        | left r =>
          cases r with
          | arg e => exact ihf _ e (hf.next e) _ ha
        | right r => exact ia _ r (ha.next r)
        | keep => exact red_pair (ha.next .fst) (ia _ .snd (ha.next .snd))
        | drop => exact ia _ .snd (ha.next .snd)
        | mapNil => exact red_nil _
        | mapCons =>
          exact red_pair (hf.apply (ha.next .fst)) (ia _ .snd (ha.next .snd))

theorem red_foldTerm {n f a xs} (hf : Red (n+1) f) (ha : Red n a)
    (hx : Red n (Language.array xs)) : Red n (foldTerm f a xs) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (hf.apply (red_pair ha (red_pair (hx.next .fst) (red_nil n)))) (hx.next .snd)

/-- Reducts of the callback or the operand are handled by accessibility.
    The actual contraction is safe by induction on the finite array. -/
theorem red_folder {n f} (hf : Red n f) : Red n (folder f) := by
  cases n with
  | zero => exact sn_one _ hf.sn
  | succ n =>
    refine ⟨sn_one _ hf.sn, ?_⟩
    induction hf.sn using SN.ind with
    | go f _ ihf =>
      intro a ha
      induction ha.sn using SN.ind with
      | go a _ ia =>
        refine neutral trivial ?_
        intro z s
        cases s with
        | left r =>
          cases r with
          | arg e => exact ihf _ e (hf.next e) _ ha
        | right r => exact ia _ r (ha.next r)
        | fold => exact red_foldTerm hf (ha.next .fst) ((ha.next .snd).next .fst)

theorem sn_field {x} (h : SN (obj x)) : SN x := by
  generalize he : obj x = a at h
  induction h using SN.ind generalizing x with
  | go a _ ih =>
    subst a
    exact .intro _ (fun _ s => ih _ (.arg s) rfl)

/-- Field inversion. At height zero only accessibility is needed.
Above it, the lookup rule recovers reducibility one level lower. -/
theorem red_field {x n} (h : Red n (obj x)) : Red (n-1) x := by
  cases n with
  | zero => exact sn_field h.sn
  | succ n => exact (h.apply (red_atom _)).next .lookup

theorem Mix.red {a b z} (h : Mix a b z) {n} (ha : Red n a) (hb : Red n b) :
    Red n z := by
  induction h generalizing n with
  | left => exact ha
  | right => exact hb
  | nil => exact red_nil _
  | lhead _ ih => exact ih (ha.next .fst) hb
  | ltail _ ih => exact ih (ha.next .snd) hb
  | rhead _ ih => exact ih ha (hb.next .fst)
  | rtail _ ih => exact ih ha (hb.next .snd)
  | pack _ _ i j => exact red_pair (i ha hb) (j ha hb)
  | combine _ _ _ i j k => exact k (i ha hb) (j ha hb)
  | inside _ ih =>
    have hfield := ih (red_field ha) (red_field hb)
    cases n with
    | zero => exact sn_one _ hfield.sn
    | succ n => exact red_obj hfield

theorem red_con (c n) : Red n (con c) := by
  cases n with
  | zero => exact sn_con _
  | succ n =>
    refine ⟨sn_con _, ?_⟩
    intro a ha
    have sa := ha.sn
    induction sa using SN.ind with
    | go a _ ia =>
      refine neutral trivial ?_
      intro z s
      cases s with
      | left r => cases r
      | right r => exact ia _ r (ha.next r)
      | scalar => exact red_atom _
      | keys h => exact h.red _
      | pick => exact ha
      | curryMap | curryFilter => exact red_mapper ha
      | curryFold => exact red_folder ha
      | merge m => exact m.red (ha.next .fst) (ha.next .snd)

/- The source judgement uses signed integer levels, not machine naturals. -/
abbrev Ctx := Nat → Int → Prop
def empty : Ctx := fun _ _ => False
def extend (k : Int) : Pat → Ctx → Ctx
  | .high, Γ => push (fun j => j = k) Γ
  | .low, Γ => push (fun _ => True) Γ
  | .nil, Γ => Γ
  | .cons p q, Γ => extend k p (extend k q Γ)

/--
A variable is licensed at its binder's level (high) or everywhere (low).
The two premises of app express precisely the angle-bracket rule.
A closed derivation can be reused at any level by the global rule. Definitions
are represented by finite derivations, so there is no recursive global rule.
-/
inductive Level : Ctx → Int → Tm → Prop where
  | var {Γ : Ctx} : Γ i k → Level Γ k (Tm.var i)
  | con : Level Γ k (Tm.con c)
  | lam : Level (extend k m Γ) k b → Level Γ (k+1) (Tm.lam m b)
  | app : Level Γ (k+1) f → Level Γ k a → Level Γ k (NewfoundJSON.app f a)
  | pair : Level Γ k x → Level Γ k y → Level Γ k (NewfoundJSON.pair x y)
  | obj : Level Γ k x → Level Γ (k+1) (NewfoundJSON.obj x)
  | folder : Level Γ k f → Level Γ k (NewfoundJSON.folder f)
  | mapper : Level Γ k f → Level Γ k (NewfoundJSON.mapper f)
  | global : Level empty k t → Level Γ j t

def Valid (d : Int) (Γ : Ctx) (σ : Nat → Tm) : Prop :=
  ∀ i k, Γ i k → Red (k - d).toNat (σ i)

theorem valid_match {d Γ σ p k a xs} (h : Valid d Γ σ)
    (ha : Red (k-d).toNat a) (ad : Matches p a xs) :
    Valid d (extend k p Γ) (put xs σ) := by
  induction ad generalizing Γ σ with
  | high =>
    intro i j hj
    cases i with
    | succ i => exact h i j hj
    | zero =>
      change j = k at hj
      subst j
      exact ha
  | low pure =>
    intro i j hj
    cases i with
    | succ i => exact h i j hj
    | zero => exact pure.red _
  | nil => exact h
  | cons _ _ ix iy =>
    rw [put_append]
    exact ix (iy h (ha.next .snd)) (ha.next .fst)

/--
The lower bound is existential and can be arbitrarily decreased. This
formulation handles negative source levels, a different minimum for each
subtree, and independent shifts of each use of a closed global.
-/
def Sound (Γ : Ctx) (k : Int) (t : Tm) : Prop :=
  ∃ lo : Int, ∀ d : Int, d ≤ lo → ∀ σ, Valid d Γ σ → Red (k - d).toNat (sub σ t)

theorem height {k d : Int} (h : d ≤ k) :
    (k + 1 - d).toNat = (k - d).toNat + 1 := by omega

/-- Fundamental lemma of reducibility. The application case picks a common
floor. The global case moves the floor by exactly the change in level. -/
theorem fundamental {Γ k t} (h : Level Γ k t) : Sound Γ k t := by
  induction h with
  | @var i k Γ h =>
    exact ⟨k, fun _ _ _ valid => valid i k h⟩
  | @con Γ k c => exact ⟨k, fun _ _ _ _ => red_con c _⟩
  | @lam k m Γ b _ ih =>
    obtain ⟨lo, ih⟩ := ih
    refine ⟨min k lo, ?_⟩
    intro d hd σ valid
    rw [height (by omega)]
    apply red_lam
    intro a xs ha ok
    rw [← ok.length, inst_lift]
    exact ih d (by omega) _ (valid_match valid ha ok)
  | @app Γ k f a _ _ ihf iha =>
    obtain ⟨lf, ihf⟩ := ihf
    obtain ⟨la, iha⟩ := iha
    refine ⟨min k (min lf la), ?_⟩
    intro d hd σ valid
    have hf := ihf d (by omega) σ valid
    rw [height (by omega)] at hf
    exact hf.apply (iha d (by omega) σ valid)
  | pair _ _ ihx ihy =>
    obtain ⟨lx, ihx⟩ := ihx
    obtain ⟨ly, ihy⟩ := ihy
    exact ⟨min lx ly, fun d hd σ v =>
      red_pair (ihx d (by omega) σ v) (ihy d (by omega) σ v)⟩
  | @obj Γ k x _ ih =>
    obtain ⟨lo, ih⟩ := ih
    refine ⟨min k lo, ?_⟩
    intro d hd σ valid
    rw [height (by omega)]
    exact red_obj (ih d (by omega) σ valid)
  | folder _ ih =>
    obtain ⟨lo, ih⟩ := ih
    exact ⟨lo, fun d hd σ v => red_folder (ih d hd σ v)⟩
  | mapper _ ih =>
    obtain ⟨lo, ih⟩ := ih
    exact ⟨lo, fun d hd σ v => red_mapper (ih d hd σ v)⟩
  | @global k t Γ j _ ih =>
    obtain ⟨lo, ih⟩ := ih
    refine ⟨lo + j - k, ?_⟩
    intro d hd σ _
    have ht := ih (d + k - j) (by omega) σ (fun _ _ h => False.elim h)
    rwa [show k - (d + k - j) = j - d by omega] at ht

/-- The main theorem. It also applies to open terms. -/
theorem strong_normalisation {Γ k t} (h : Level Γ k t) : SN t := by
  obtain ⟨lo, sound⟩ := fundamental h
  have r := sound lo (Int.le_refl _) var (fun i _ _ => red_var _ i)
  rw [sub_id] at r
  exact r.sn

theorem no_infinite_reduction {Γ k t} (h : Level Γ k t) :
    ¬ ∃ f : Nat → Tm, f 0 = t ∧ ∀ i, Step (f i) (f (i+1)) := by
  rintro ⟨f, hf, steps⟩
  have sn := strong_normalisation h
  clear h
  induction sn using SN.ind generalizing f with
  | go t _ ih =>
    subst t
    exact ih _ (steps 0) (fun i => f (i+1)) rfl (fun i => steps (i+1))

#print axioms strong_normalisation
#print axioms no_infinite_reduction

/- An executable stratification pass on expanded syntax. It needs no global
environment once acyclic references have been expanded at their uses. -/
abbrev Env := Nat → Int → Bool

def extendB (k : Int) : Pat → Env → Env
  | .high, Γ => push (fun j => j == k) Γ
  | .low, Γ => push (fun _ => true) Γ
  | .nil, Γ => Γ
  | .cons p q, Γ => extendB k p (extendB k q Γ)

def asCtx (Γ : Env) : Ctx := fun i k => Γ i k = true

theorem extend_agrees (k : Int) (p : Pat) (Γ : Env) :
    asCtx (extendB k p Γ) = extend k p (asCtx Γ) := by
  induction p generalizing Γ with
  | high =>
    funext i j
    cases i with
    | zero => exact propext beq_iff_eq
    | succ => rfl
  | low =>
    funext i j
    cases i with
    | zero => exact propext ⟨fun _ => trivial, fun _ => rfl⟩
    | succ => rfl
  | nil => rfl
  | cons p q ip iq => rw [extendB, ip, iq, extend]

def check (Γ : Env) (k : Int) : Tm → Bool
  | .var i => Γ i k
  | .con _ => true
  | .lam p b => check (extendB (k-1) p Γ) (k-1) b
  | .one .obj t => check Γ (k-1) t
  | .one .folder t => check Γ k t
  | .one .mapper t => check Γ k t
  | .two .app f a => check Γ (k+1) f && check Γ k a
  | .two .pair x y => check Γ k x && check Γ k y

theorem check_sound {Γ k t} (h : check Γ k t = true) : Level (asCtx Γ) k t := by
  induction t generalizing Γ k with
  | var i => exact .var h
  | con => exact .con
  | lam m b ih =>
    simp only [check] at h
    have e := ih h
    rw [extend_agrees] at e
    simpa using Level.lam e
  | one op x ih =>
    cases op with
    | obj =>
      simp only [check] at h
      simpa using Level.obj (ih h)
    | folder =>
      simp only [check] at h
      exact .folder (ih h)
    | mapper =>
      simp only [check] at h
      exact .mapper (ih h)
  | two op x y ix iy =>
    cases op <;> simp only [check, Bool.and_eq_true] at h
    · exact .app (ix h.1) (iy h.2)
    · exact .pair (ix h.1) (iy h.2)

def checked (t : Tm) : Bool := check (fun _ _ => false) 0 t

theorem checked_SN {t} (h : checked t = true) : SN t :=
  strong_normalisation (check_sound (Γ := fun _ _ => false) (k := 0) h)

theorem checked_no_infinite_reduction {t} (h : checked t = true) :
    ¬ ∃ f : Nat → Tm, f 0 = t ∧ ∀ i, Step (f i) (f (i+1)) :=
  no_infinite_reduction (check_sound (Γ := fun _ _ => false) (k := 0) h)

#print axioms checked_SN
#print axioms checked_no_infinite_reduction


/- From the auxiliary system to direct, source-shaped contractions.

The auxiliary calculus may project either component of a pair at any time.
Here no such rule is present. For example, a lookup returns a selected
field directly, and a fully applied Map produces the list of applications
in one contraction. Each direct step, in any context, costs at least one
auxiliary step. -/
namespace Language

abbrev Path := Relation.TransGen Step

theorem lift_path {x y} (p : Path x y) (F : Tm → Tm)
    (l : ∀ {a b}, Step a b → Step (F a) (F b)) : Path (F x) (F y) := by
  induction p with
  | single e => exact .single (l e)
  | tail _ e ih => exact .tail ih (l e)


theorem field_path {x xs} (h : x ∈ xs) : Path (array xs) x := by
  induction h with
  | head => exact .single .fst
  | tail _ _ ih => exact Relation.TransGen.trans (.single .snd) ih

theorem map_path (f : Tm) (xs : List Tm) :
    Path (app (mapper f) (array xs)) (array (xs.map (app f))) := by
  induction xs with
  | nil => exact .single .mapNil
  | cons x xs ih =>
    exact Relation.TransGen.trans (.single .mapCons)
      (lift_path ih (pair (app f x)) (fun e => .right e))

/-- The auxiliary mapper allows either decision on each input cell.
    The named rules below the erasure boundary check the actual Booleans. -/
theorem filter_path (f : Tm) {ys xs : List Tm} (h : ys.Sublist xs) :
    Path (app (mapper f) (array xs)) (array ys) := by
  induction h with
  | slnil => exact .single .mapNil
  | cons _ _ ih => exact Relation.TransGen.trans (.single .drop) ih
  | cons₂ x _ ih =>
    exact Relation.TransGen.trans (.single .keep)
      (lift_path ih (pair x) (fun e => .right e))

/--
A key-erased object with default is the pair of its table and its fallback.
The real key determines which hit/miss rule applies. We allow either.
Numbers, booleans and strings are all represented by the atom. Either branch
of a conditional may be chosen. Pattern matching, array length and the
level distinction between a table and each field are retained.
-/
inductive Reduce : Tm → Tm → Prop where
  | body : Reduce b b' → Reduce (lam p b) (lam p b')
  | arg : Reduce a a' → Reduce (one u a) (one u a')
  | left : Reduce a a' → Reduce (two op a b) (two op a' b)
  | right : Reduce b b' → Reduce (two op a b) (two op a b')
  | beta : Matches p a xs → Reduce (app (lam p b) a) (inst b xs)
  | lookup : v ∈ vs → Reduce (app (obj (array vs)) key) v
  | hit : v ∈ vs → Reduce (app (pair (obj (array vs)) (lam p b)) key) v
  | miss : Matches p a xs →
      Reduce (app (pair (obj (array vs)) (lam p b)) a) (inst b xs)
  | scalar : Reduce (app (con .prim) a) (con .atom)
  | keys : Data z → Reduce (app (con .keys) a) z
  | yes : Reduce (app (con .pick) (array [c, t, e])) t
  | no : Reduce (app (con .pick) (array [c, t, e])) e
  | fold : Reduce (app (app (con .fold) f) (array [a,array xs])) (foldTerm f a xs)
  | map : Reduce (app (app (con .map) f) (array xs)) (array (xs.map (app f)))
  -- Erasure forgets Boolean values. Expose all predicate calls for
  -- recursive descent, or contract to any ordered sublist for the result.
  | tests : Reduce (app (app (con .filter) f) (array xs)) (array (xs.map (app f)))
  | filter : ys.Sublist xs → Reduce (app (app (con .filter) f) (array xs)) (array ys)
  | merge : Mix a b z → Reduce (app (con .merge) (array [a,b])) z

theorem simulate {x y} (r : Reduce x y) : Path x y := by
  induction r with
  | body _ ih => exact lift_path ih (lam _) (fun e => .body e)
  | arg _ ih => exact lift_path ih (one _) (fun e => .arg e)
  | left _ ih => exact lift_path ih (fun t => two _ t _) (fun e => .left e)
  | right _ ih => exact lift_path ih (two _ _) (fun e => .right e)
  | beta h => exact .single (.beta h)
  | lookup h => exact Relation.TransGen.trans (.single .lookup) (field_path h)
  | hit h =>
    exact Relation.TransGen.trans (.tail (.single (.left .fst)) .lookup) (field_path h)
  | miss h => exact .tail (.single (.left .snd)) (.beta h)
  | scalar => exact .single .scalar
  | keys h => exact .single (.keys h)
  | yes => exact .tail (.tail (.single .pick) .snd) .fst
  | no => exact .tail (.tail (.tail (.single .pick) .snd) .snd) .fst
  | fold => exact .tail (.single (.left .curryFold)) .fold
  | map => exact Relation.TransGen.trans (.single (.left .curryMap)) (map_path _ _)
  | tests => exact Relation.TransGen.trans (.single (.left .curryFilter)) (map_path _ _)
  | filter h => exact Relation.TransGen.trans (.single (.left .curryFilter)) (filter_path _ h)
  | merge h => exact .single (.merge (.rhead h))

abbrev Terminates (t : Tm) := Acc (fun u v => Reduce v u) t

/-- Descend an arbitrary positive number of auxiliary steps. -/
theorem transfer {t} (ht : SN t) : Terminates t := by
  suffices ∀ z, SN z → Terminates z ∧ (∀ u, Path z u → Terminates u) from (this t ht).1
  intro z hz
  induction hz using SN.ind with
  | go z _ ih =>
    have down : ∀ u, Path z u → Terminates u := by
      intro u path
      have split : ∀ {a b}, Path a b → Step a b ∨ ∃ m, Step a m ∧ Path m b := by
        intro a b p
        induction p with
        | single e => exact .inl e
        | tail _ e ip =>
          rcases ip with f | ⟨m,f,rest⟩
          · exact .inr ⟨_,f,.single e⟩
          · exact .inr ⟨m,f,.tail rest e⟩
      rcases split path with e | ⟨m, e, rest⟩
      · exact (ih _ e).1
      · exact (ih m e).2 _ rest
    exact ⟨.intro _ (fun _ r => down _ (simulate r)), down⟩

theorem strong_normalisation {Γ k t} (h : Level Γ k t) : Terminates t :=
  transfer (NewfoundJSON.strong_normalisation h)

theorem checked_normalisation {t} (h : checked t = true) : Terminates t :=
  transfer (checked_SN h)

theorem no_infinite_reduction {t} (h : checked t = true) :
    ¬ ∃ f : Nat → Tm, f 0 = t ∧ ∀ i, Reduce (f i) (f (i+1)) := by
  rintro ⟨f, hf, steps⟩
  have sn := checked_normalisation h
  clear h
  induction sn generalizing f with
  | intro t _ ih =>
    subst t
    exact ih _ (steps 0) (fun i => f (i+1)) rfl (fun i => steps (i+1))

#print axioms strong_normalisation
#print axioms checked_normalisation
#print axioms no_infinite_reduction

end Language

/- Sanity checks. The raw syntax really does admit a loop. -/
namespace Examples

def delta := lam .high (app (var 0) (var 0))
def omegaTerm := app delta delta

theorem omega_loops : Step omegaTerm omegaTerm :=
  Step.beta (m := .high) (b := app (var 0) (var 0)) (a := delta) .high

theorem omega_loops_direct : Language.Reduce omegaTerm omegaTerm :=
  Language.Reduce.beta (p := .high) (b := app (var 0) (var 0)) (a := delta) .high

theorem omega_not_SN : ¬ SN omegaTerm := by
  suffices ∀ t, SN t → Step t t → False from fun h => this _ h omega_loops
  intro t ht
  induction ht using SN.ind with
  | go t _ ih => exact fun e => ih t e e

theorem omega_unstratifiable (Γ k) : ¬ Level Γ k omegaTerm :=
  fun h => omega_not_SN (strong_normalisation h)

example : checked omegaTerm = false := by decide

-- Level checking alone permits a low name in both positions. A function
-- cannot pass the data check at the low binder, so no loop is obtained.
def lowDelta := lam .low (app (var 0) (var 0))
example : SN (app lowDelta lowDelta) := checked_SN (by decide)
example : ¬ ∃ xs, Matches .low lowDelta xs := by
  rintro ⟨xs, h⟩
  cases h with
  | low d => cases d

-- TWICE = {$f: {$x: <$f> <$f> $x}}
def twice := lam .high (lam .high (app (var 1) (app (var 1) (var 0))))
theorem twice_twice : SN (app twice twice) := checked_SN (by decide)
theorem twice_map : SN (app twice (con .map)) := checked_SN (by decide)

-- THEN = {[$f, $g]: {x: <$g> <$f> x}}
def compose := lam (.cons .high (.cons .high .nil))
  (lam .low (app (var 2) (app (var 1) (var 0))))

example : SN compose := checked_SN (by decide)

-- The pair pattern binds $f first and $g second. After substitution
-- the inner low-bound argument remains variable 0.
example : Step (app compose (pair twice (pair (con .map) (con .nil))))
    (lam .low (app (con .map) (app twice (var 0)))) :=
  Step.beta (b := lam .low (app (var 2) (app (var 1) (var 0))))
    (.cons .high (.cons .high .nil))

end Examples
end NewfoundJSON
