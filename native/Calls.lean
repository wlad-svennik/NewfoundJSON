/-
Termination of evaluator recursion. A big-step theorem by itself only
describes computations that return. Here a pending call is allowed to
enter a fresh call after any successful prefix, with no hypothesis that
the pending call or the fresh call returns.
-/
import Correspondence

namespace Bridge
open NewfoundJSON NewfoundJSON.Language

/-- The evaluated prefix of a left-associated expression. Its syntax and
    proof are erased, so the evaluator only carries a value and a list tail. -/
def Prefix (f seed : E) (xs : List E) (a : E) (ys : List E) : Prop :=
  ∃ t, foldExpr f seed xs = foldExpr f t ys ∧ Run .eval t a

theorem Prefix.done {f seed xs a} (h : Prefix f seed xs a []) :
    Run .eval (foldExpr f seed xs) a := by
  obtain ⟨t,eq,r⟩ := h
  rw [eq]; exact r

theorem Prefix.more {p b seed xs a x rest y bs v}
    (h : Prefix (.lam p b) seed xs a (x::rest)) (rx : Run .eval x y)
    (m : bindArgs p (arr [a,y]) = some bs) (rv : Run .eval (replace (dict bs) b) v) :
    Prefix (.lam p b) seed xs v rest := by
  obtain ⟨t,eq,r⟩ := h
  exact ⟨_,eq,.strict .lambda (.cell r (.cell rx .nil)) (.beta m rv)⟩

/-- The immediate subcomputations inside dispatch. branch covers the
condition, either branch and both short-circuit operands. -/
inductive Dispatch : E → E → E → Prop where
  | beta : bindArgs p a = some bs →
      Dispatch (.lam p b) a (replace (dict bs) b)
  | miss : keyLookup xs a = none → bindArgs p a = some bs →
      Dispatch (table xs (some (p,b))) a (replace (dict bs) b)
  | foldSeed : Dispatch (.ap (.fn "Fold") f) (arr [a,arr xs]) a
  | foldItem : Prefix f seed xs a (x::rest) →
      Dispatch (.ap (.fn "Fold") f) (arr [seed,arr xs]) x
  | foldBody : Prefix (.lam p b) seed xs a (x::rest) → Run .eval x y →
      bindArgs p (arr [a,y]) = some bs →
      Dispatch (.ap (.fn "Fold") (.lam p b)) (arr [seed,arr xs]) (replace (dict bs) b)
  | fold : Dispatch (.ap (.fn "Fold") f) (arr [a,arr xs]) (foldExpr f a xs)
  | test : a ∈ xs → Dispatch (.ap (.fn "Filter") f) (arr xs) (.ap f a)
  | item : a ∈ xs → Dispatch (.ap (.fn "Map") f) (arr xs) (.ap f a)
  | branch : op ∈ ["If","And","Or"] → e ∈ xs → Dispatch (.fn op) (arr xs) e

/-- Possible descent from one Python eval_expr frame to a direct child.
The first two app cases also handle operands of encoded scalar primitives.
The child does not need a derivation of its own success. -/
inductive Calls : E → E → Prop where
  | car : Calls (.cell k a b) a
  | cdr : Calls (.cell k a b) b
  | object : Calls (.obj a) a
  | global : Calls (.ref name t) t
  | arrayItem : x ∈ xs → Calls (arr xs) x
  | field : (key,x) ∈ xs → Calls (table xs fb) x
  | operand : x ∈ xs → Calls (.ap (.fn op) (arr xs)) x
  | lhs : Calls (.ap (.fn op) (.cell none x y)) x
  | rhs : Calls (.ap (.fn op) (.cell none x y)) y
  | callee : Calls (.ap f a) f
  | actual : Calls (.ap f a) a
  | eager : Run .eval f g → Run .eval a u → Dispatch g u child →
      Calls (.ap f a) child
  | lazy : Run .eval f (.fn op) → Dispatch (.fn op) (arr xs) child →
      Calls (.ap f (arr xs)) child

/--
Strong normalisation for a compatible relation allows a stronger induction:
one may either contract a redex, or focus on a proper subterm. This would
fail for a weak strategy that does not permit reduction inside arguments.
-/
inductive Drop : Tm → Tm → Prop where
  | reduce : Reduce a b → Drop a b
  | left : Drop (.two op a b) a
  | right : Drop (.two op a b) b
  | arg : Drop (.one u a) a
  | body : Drop (.lam p b) b

abbrev Safe (t : Tm) := Acc (fun u v => Drop v u) t

theorem Safe.down {x y} (s : Safe x) (r : Drop x y) : Safe y := s.inv r

theorem focus (x : Tm) (h : ∀ y, Reduce x y → Safe y) : Safe x := by
  induction x with
  | var i | con i =>
    constructor
    intro y d
    cases d with
    | reduce r => exact h _ r
  | lam p b ih =>
    constructor
    intro y d
    cases d with
    | reduce r => exact h _ r
    | body => exact ih (fun u r => (h _ (.body r)).down .body)
  | one op t ih =>
    constructor
    intro y d
    cases d with
    | reduce r => exact h _ r
    | arg => exact ih (fun u r => (h _ (.arg r)).down .arg)
  | two op a b i j =>
    constructor
    intro y d
    cases d with
    | reduce r => exact h _ r
    | left => exact i (fun u r => (h _ (.left r)).down .left)
    | right => exact j (fun u r => (h _ (.right r)).down .right)

theorem safe {t} (s : Terminates t) : Safe t := by
  induction s with
  | intro t _ ih => exact focus t ih

abbrev Strict := Relation.TransGen Drop

theorem strict_after {x y z} (s : Steps x y) (p : Strict y z) : Strict x z := by
  induction s generalizing z with
  | refl => exact p
  | one e => exact .trans (.single (.reduce e)) p
  | trans _ _ i j => exact i (j p)

theorem member_lt {v vs} (h : v ∈ vs) : Strict (array vs) v := by
  induction h with
  | head => exact .single .left
  | tail _ _ ih => exact .trans (.single .right) ih

theorem element_lt {x xs} (h : x ∈ xs) (ρ : Env) :
    Strict (erase ρ (arr xs)) (erase ρ x) := by
  rw [array_eq]
  exact member_lt (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem field_lt {k x xs} (h : (k,x) ∈ xs) (fb ρ) :
    Strict (erase ρ (table xs fb)) (erase ρ x) := by
  have mem : erase ρ x ∈ payload ρ xs := List.mem_map.mpr ⟨_,h,rfl⟩
  have path : Strict (obj (erase ρ (fields xs))) (erase ρ x) := by
    rw [erase_fields]
    exact .trans (.single .arg) (member_lt mem)
  cases fb with
  | none => exact path
  | some f => exact .trans (.single .left) path

theorem fold_focus {ρ f a z} (xs : List E) (h : Strict (erase ρ a) z) :
    Strict (erase ρ (foldExpr f a xs)) z := by
  induction xs generalizing a with
  | nil => exact h
  | cons _ _ ih =>
    exact ih (.trans (.single .right) (.trans (.single .left) h))

theorem dispatch_lt {f a e} (h : Dispatch f a e) (ρ) :
    Strict (erase ρ (.ap f a)) (erase ρ e) := by
  cases h with
  | beta m => exact .single (.reduce (beta_step m _ _))
  | miss _ m => exact .single (.reduce (miss_step m _ _ _))
  | branch _ mem => exact .trans (.single .right) (element_lt mem ρ)
  | foldSeed => exact .trans (.single .right) (.single .left)
  | foldItem h =>
    obtain ⟨_,eq,_⟩ := h
    refine .trans (.single (.reduce (fold_step ρ _ _ _))) ?_
    rw [eq,foldExpr]
    exact fold_focus _ (.trans (.single .right) (.trans (.single .right) (.single .left)))
  | foldBody h rx m =>
    obtain ⟨_,eq,r⟩ := h
    refine .trans (.single (.reduce (fold_step ρ _ _ _))) ?_
    rw [eq,foldExpr]
    apply fold_focus
    exact strict_after (.binary .refl (.binary (forward r ρ) (.binary (forward rx ρ) .refl)))
      (.single (.reduce (beta_step m _ _)))
  | fold => exact .single (.reduce (fold_step _ _ _ _))
  | @test xs a g mem =>
    have hmem : E.ap g a ∈ xs.map (E.ap g) := List.mem_map.mpr ⟨_,mem,rfl⟩
    exact .trans (.single (.reduce (tests_step ρ g xs))) (element_lt hmem ρ)
  | @item xs a g mem =>
    have hmem : E.ap g a ∈ xs.map (E.ap g) := List.mem_map.mpr ⟨_,mem,rfl⟩
    exact .trans (.single (.reduce (map_step ρ g xs))) (element_lt hmem ρ)

/-- A global reference is transparent when erased. Dereferencing it
strictly decreases the size of the already linked named expression. -/
theorem call_lt {a b} (c : Calls a b) (ρ) :
    Strict (erase ρ a) (erase ρ b) ∨
      (erase ρ a = erase ρ b ∧ sizeOf b < sizeOf a) := by
  cases c with
  | car => exact .inl (.single .left)
  | cdr => exact .inl (.single .right)
  | object => exact .inl (.single .arg)
  | global => exact .inr ⟨rfl, by simp; omega⟩
  | arrayItem mem => exact .inl (element_lt mem _)
  | field mem => exact .inl (field_lt mem _ _)
  | operand mem => exact .inl (.trans (.single .right) (element_lt mem _))
  | lhs => exact .inl (.trans (.single .right) (.single .left))
  | rhs => exact .inl (.trans (.single .right) (.single .right))
  | callee => exact .inl (.single .left)
  | actual => exact .inl (.single .right)
  | eager rf ra d =>
    exact .inl (strict_after (Steps.binary (op := .app) (forward rf ρ) (forward ra ρ))
      (dispatch_lt d ρ))
  | lazy rf d =>
    exact .inl (strict_after (Steps.binary (op := .app) (forward rf ρ) .refl)
      (dispatch_lt d ρ))

abbrev CallsEnd (e : E) := Acc (fun b a => Calls a b) e

theorem strict_safe {t} (s : Safe t) : Acc (fun b a => Strict a b) t := by
  induction s with
  | intro a _ ih =>
    constructor
    intro b h
    induction h with
    | single e => exact ih _ e
    | tail _ e s => exact s.inv (Relation.TransGen.single e)

theorem eval_accessible {t} (s : Safe t) :
    ∀ e, erase nilEnv e = t → CallsEnd e := by
  have acc := strict_safe s
  clear s
  induction acc with
  | intro t _ ih =>
    intro e
    induction e using (measure (fun e : E => sizeOf e)).wf.induction with
    | h e small =>
      intro eq
      constructor
      intro u c
      rcases call_lt c nilEnv with strict | ⟨same,lt⟩
      · rw [eq] at strict
        exact ih _ strict u rfl
      · exact small u lt (same.symm.trans eq)

theorem no_recursion {e} (c : checked (erase nilEnv e) = true) : CallsEnd e :=
  eval_accessible (safe (checked_normalisation c)) e rfl

theorem no_infinite_calls {e} (c : checked (erase nilEnv e) = true) :
    ¬ ∃ f : Nat → E, f 0 = e ∧ ∀ i, Calls (f i) (f (i+1)) := by
  rintro ⟨f,rfl,h⟩
  have a := no_recursion c
  clear c
  generalize he : f 0 = t at a
  induction a generalizing f with
  | intro t _ ih =>
    subst t
    exact ih _ (h 0) (fun i => f (i+1)) (fun i => h (i+1)) rfl

#print axioms no_infinite_calls
end Bridge
