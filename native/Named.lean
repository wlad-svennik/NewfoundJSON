/-
NewfoundJSON — named runtime syntax and the substitution theorem.
The target is imported unchanged. Only the closed-argument branch of
_subst_binder is reachable during ordinary closed program evaluation.
-/
import NewfoundJSON
namespace Bridge
open NewfoundJSON

inductive P where
  | hi (x : String)
  | lo (x : String)
  | nil
  | cons (p q : P)

def shape : P → Pat
  | .hi _ => .high
  | .lo _ => .low
  | .nil => .nil
  | .cons p q => .cons (shape p) (shape q)

def names : P → List String
  | .hi x | .lo x => [x]
  | .nil => []
  | .cons p q => names p ++ names q

theorem arity (p : P) : (shape p).arity = (names p).length := by
  induction p <;> simp [shape, names, Pat.arity, *]

/-- A cell carries a field name for dictionaries, no name for an array.
The extra outer pair for a default holds the table and its fallback lambda.
A ref records one call to a previously linked global definition. -/
inductive E where
  | v (x : String)
  | g (x : String)
  | ref (name : String) (rhs : E)
  | lit (tag payload : String)
  | fn (op : String)
  | nil
  | lam (p : P) (body : E)
  | obj (fields : E)
  | cell (key : Option String) (x xs : E)
  | ap (f a : E)

abbrev Env := String → Tm
abbrev Defs := String → E
abbrev Bindings := List (String × E)
abbrev nilEnv : Env := fun _ => .con .atom
def tags : String → K
  | "If" => .pick
  | "Merge" => .merge
  | "Keys" => .keys
  | "Map" => .map
  | "Filter" => .filter
  | "Fold" => .fold
  | _ => .prim

def under : List String → Env → Env
  | [], ρ => ρ
  | x::xs, ρ => fun y =>
      if y = x then .var 0 else ren Nat.succ (under xs ρ y)

def erase (ρ : Env) : E → Tm
  | .v x => ρ x
  | .g _ => .con .atom  -- placeholders are filled by link before evaluation
  | .ref _ t => erase ρ t
  | .lit .. => .con .atom
  | .fn op => .con (tags op)
  | .nil => .con .nil
  | .lam p b => .lam (shape p) (erase (under (names p) ρ) b)
  | .obj xs => obj (erase ρ xs)
  | .cell _ a b => pair (erase ρ a) (erase ρ b)
  | .ap f a => app (erase ρ f) (erase ρ a)

def link (δ : Defs) : E → E
  | .g x => .ref x (δ x)
  | .ref name t => .ref name (link δ t)
  | .lam p b => .lam p (link δ b)
  | .obj fs => .obj (link δ fs)
  | .cell k a b => .cell k (link δ a) (link δ b)
  | .ap f a => .ap (link δ f) (link δ a)
  | t => t

def inScope (xs : List String) : E → Bool
  | .v x => xs.contains x
  | .g _ => false
  | .ref _ t | .obj t => inScope xs t
  | .lam p b => inScope (names p ++ xs) b
  | .cell _ x y | .ap x y => inScope xs x && inScope xs y
  | _ => true

def pureJSON : E → Bool
  | .lit .. | .nil => true
  | .obj t => pureJSON t
  | .cell _ x y => pureJSON x && pureJSON y
  | _ => false

theorem pure_data {a} (h : pureJSON a = true) (ρ) : Data (erase ρ a) := by
  induction a <;> simp [pureJSON] at h
  case lit => exact .atom
  case nil => exact .nil
  case obj ih => exact .obj (ih h)
  case cell ix iy => exact .pair (ix h.1) (iy h.2)

theorem under_eq {xs : List String} {ρ τ : Env}
    (h : ∀ x ∈ xs, ρ x = τ x) (ys : List String) :
    ∀ x ∈ ys ++ xs, under ys ρ x = under ys τ x := by
  induction ys with
  | nil => exact h
  | cons y ys ih =>
    intro x hx
    simp only [under]
    by_cases e : x = y
    · simp [e]
    · simp only [List.cons_append, List.mem_cons, e, false_or] at hx
      simp [e, ih x hx]

theorem erase_eq {a xs} (hs : inScope xs a = true) {ρ τ}
    (h : ∀ x ∈ xs, ρ x = τ x) : erase ρ a = erase τ a := by
  induction a generalizing xs ρ τ <;> simp [inScope] at hs <;> simp only [erase]
  case v x => exact h x hs
  case ref ih => exact ih hs h
  case lam p b ih => rw [ih hs (under_eq h (names p))]
  case obj ih => rw [ih hs h]
  case cell ix iy => rw [ix hs.1 h, iy hs.2 h]
  case ap ix iy => rw [ix hs.1 h, iy hs.2 h]

theorem under_ren (xs : List String) (ρ : Env) (r : Nat → Nat) :
    (fun y => ren (ups xs.length r) (under xs ρ y)) =
      under xs (fun y => ren r (ρ y)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext y
    simp only [List.length_cons, ups, under]
    by_cases h : y = x
    · simp only [if_pos h]; rfl
    · simp only [if_neg h, ← ih]
      rw [ren_ren, ren_ren]; rfl

theorem erase_ren (a ρ r) :
    ren r (erase ρ a) = erase (fun y => ren r (ρ y)) a := by
  induction a generalizing ρ r <;> simp [erase, app, pair, obj, ren, *, arity, under_ren]

theorem closed_ren {t} (h : inScope [] t = true) (ρ τ r) :
    ren r (erase ρ t) = erase τ t := by
  rw [erase_ren]
  exact erase_eq h (by simp)

theorem under_sub (xs : List String) (ρ : Env) (σ) :
    (fun y => sub (lifts xs.length σ) (under xs ρ y)) =
      under xs (fun y => sub σ (ρ y)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext y
    simp only [List.length_cons, lifts, under]
    by_cases h : y = x
    · simp only [if_pos h]; rfl
    · simp only [if_neg h, ← ih]
      rw [sub_ren, ren_sub]; rfl

theorem erase_sub (a ρ σ) :
    sub σ (erase ρ a) = erase (fun y => sub σ (ρ y)) a := by
  induction a generalizing ρ σ <;> simp [erase, app, pair, obj, sub, *, arity, under_sub]

abbrev Dict := String → Option E
def hide (xs : List String) (d : Dict) : Dict :=
  fun x => if x ∈ xs then none else d x

def replace (d : Dict) : E → E
  | .v x => (d x).getD (.v x)
  | .ref name t => .ref name (replace d t)
  | .lam p b => .lam p (replace (hide (names p) d) b)
  | .obj fs => .obj (replace d fs)
  | .cell k x y => .cell k (replace d x) (replace d y)
  | .ap x y => .ap (replace d x) (replace d y)
  | x => x

def fits (d : Dict) : Prop := ∀ x t, d x = some t → inScope [] t = true
def assign (d : Dict) (ρ : Env) : Env :=
  fun x => match d x with
  | none => ρ x
  | some t => erase ρ t

theorem hide_fits {d} (h : fits d) (xs) : fits (hide xs d) := by
  intro x t e
  unfold hide at e
  split at e
  · contradiction
  · exact h x t e

theorem assign_under {d} (h : fits d) (xs : List String) (ρ) :
    assign (hide xs d) (under xs ρ) = under xs (assign d ρ) := by
  induction xs with
  | nil =>
    have e : hide [] d = d := by funext x; simp [hide]
    rw [e]; rfl
  | cons x xs ih =>
    funext y
    rw [under, under, ← ih]
    by_cases hy : y = x
    · subst y; simp [assign, hide, under]
    · have e : hide (x::xs) d y = hide xs d y := by simp [hide, hy]
      simp only [assign, e, if_neg hy]
      cases he : hide xs d y with
      | none => simp [under, hy]
      | some t => exact (closed_ren (hide_fits h xs y t he) _ _ _).symm

theorem erase_replace (a) {d} (h : fits d) (ρ) :
    erase ρ (replace d a) = erase (assign d ρ) a := by
  induction a generalizing d ρ <;> simp only [erase, replace]
  case v x => unfold assign; cases d x <;> rfl
  case ref ih => exact ih h _
  case lam p b ih => rw [ih (hide_fits h _) _, assign_under h]
  case obj ih => rw [ih h]
  case cell ix iy => rw [ix h, iy h]
  case ap ix iy => rw [ix h, iy h]

def dict : Bindings → Dict
  | [] => fun _ => none
  | (x,v)::vs => fun y => if y = x then some v else dict vs y

def values (ρ : Env) (bs : Bindings) := bs.map (fun kv => erase ρ kv.2)

theorem open_names (bs : Bindings) (ρ : Env) :
    (fun x => sub (put (values ρ bs) Tm.var) (under (bs.map Prod.fst) ρ x)) =
       assign (dict bs) ρ := by
  induction bs with
  | nil =>
    funext x
    exact sub_id _
  | cons z zs ih =>
    rcases z with ⟨y,t⟩
    funext x
    by_cases he : x = y
    · subst x; simp [assign, dict, under, values, sub, put, push]
    · have eq := congrFun ih x
      simp only [assign] at eq
      simp only [List.map_cons, under, assign, dict, if_neg he]
      rw [sub_ren]
      exact eq

/-- Python-style, simultaneous named substitution agrees with the model's
de Bruijn instantiation, even beneath shadowing and tuple patterns. -/
theorem named_beta {bs : Bindings} {p : P} (ns : bs.map Prod.fst = names p)
    (closed : fits (dict bs)) (b : E) (ρ) :
    erase ρ (replace (dict bs) b) =
      inst (erase (under (names p) ρ) b) (values ρ bs) := by
  rw [erase_replace b closed]
  unfold inst
  rw [erase_sub, ← ns, open_names]

/-- Successful match_pat + bind_pat on closed arguments. The closedness
test makes the precondition for the fast branch of _subst_binder explicit. -/
def bindArgs : P → E → Option Bindings
  | .hi x, a => if inScope [] a then some [(x,a)] else none
  | .lo x, a => if inScope [] a && pureJSON a then some [(x,a)] else none
  | .nil, .nil => some []
  | .cons p q, .cell none a b => do
    let xs ← bindArgs p a
    let ys ← bindArgs q b
    return xs ++ ys
  | _, _ => none

theorem dict_append (xs ys : Bindings) (z) :
    dict (xs ++ ys) z = (dict xs z).or (dict ys z) := by
  induction xs with
  | nil => rfl
  | cons xy xs ih =>
    rcases xy with ⟨x,a⟩
    simp only [List.cons_append, dict]
    split
    · rfl
    · exact ih

theorem fits_append {xs ys : Bindings} (a : fits (dict xs)) (b : fits (dict ys)) :
    fits (dict (xs ++ ys)) := by
  intro x t h
  rw [dict_append] at h
  cases e : dict xs x with
  | none => rw [e] at h; exact b x t h
  | some v => rw [e] at h; cases h; exact a x _ e

theorem fits_one {a} (x) (h : inScope [] a = true) : fits (dict [(x,a)]) := by
  intro y t hy
  simp [dict] at hy
  exact hy.2 ▸ h

theorem binding {p a bs} (h : bindArgs p a = some bs) (ρ : Env) :
    bs.map Prod.fst = names p ∧ fits (dict bs) ∧
    Matches (shape p) (erase ρ a) (values ρ bs) := by
  induction p generalizing a bs with
  | hi x =>
    simp only [bindArgs] at h
    split at h
    · rename_i ok; cases h; exact ⟨rfl, fits_one _ ok, .high⟩
    · cases h
  | lo x =>
    simp only [bindArgs] at h
    split at h
    · rename_i ok
      rw [Bool.and_eq_true] at ok
      cases h
      exact ⟨rfl, fits_one _ ok.1, .low (pure_data ok.2 _)⟩
    · cases h
  | nil =>
    cases a <;> simp [bindArgs] at h
    subst bs
    exact ⟨rfl, ⟨(by intro x t e; cases e), .nil⟩⟩
  | cons p q ip iq =>
    cases a <;> try cases h
    case cell key a b =>
      cases key <;> try cases h
      cases ha : bindArgs p a with
      | none => simp [bindArgs, ha] at h
      | some xs =>
        cases hb : bindArgs q b with
        | none => simp [bindArgs, ha, hb] at h
        | some ys =>
          simp [bindArgs, ha, hb] at h
          subst bs
          obtain ⟨ex,fx,mx⟩ := ip ha
          obtain ⟨ey,fy,my⟩ := iq hb
          exact ⟨by simp [names, ex, ey], fits_append fx fy,
            by rw [values, List.map_append]; exact .cons mx my⟩

end Bridge
