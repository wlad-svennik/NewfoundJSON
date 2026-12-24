/-
Named, signed-depth checking and top-level definitions.
Python counts depth inward on braces and outward on angle brackets.
Here the checker works on the parsed AST. Tokenisation is not assumed
to have been verified. The same globals may be used at different levels.
-/
import Calls
namespace Bridge
open NewfoundJSON NewfoundJSON.Language

abbrev Known := String → Bool
abbrev Scope := String → Int → Bool

def blank : Scope := fun _ _ => false
def noNames : Known := fun _ => false

def enter (d : Int) : P → Scope → Scope
  | .hi x, s => fun y j => if y = x then j == d else s y j
  | .lo x, s => fun y j => if y = x then true else s y j
  | .nil, s => s
  | .cons p q, s => enter d p (enter d q s)

def scanDepth (g : Known) (s : Scope) (d : Int) : E → Bool
  | .v x => s x d
  | .g x => g x
  | .ref .. => false -- internal form, never parsed
  | .lit .. | .fn _ | .nil => true
  | .lam p b => decide (names p).Nodup && scanDepth g (enter (d+1) p s) (d+1) b
  | .obj fs => scanDepth g s (d+1) fs
  | .cell _ a b => scanDepth g s d a && scanDepth g s d b
  | .ap f a => scanDepth g s (d-1) f && scanDepth g s d a

theorem enter_shift {s t : Scope} {offset : Int}
    (h : ∀ x j, s x j = t x (j + offset)) (p d) :
    ∀ x j, enter d p s x j = enter (d + offset) p t x (j+offset) := by
  induction p generalizing s t with
  | hi y =>
    intro x j
    by_cases e : x = y
    · simp only [enter, if_pos e]
      apply Bool.eq_iff_iff.mpr
      simp
    · simp [enter,e,h]
  | lo y =>
    intro x j
    by_cases e : x = y <;> simp [enter,e,h]
  | nil => exact h
  | cons p q i k => exact i (k h)

theorem shift_depth {s t : Scope} {offset : Int}
    (h : ∀ x j, s x j = t x (j + offset)) (g d e) :
    scanDepth g s d e = scanDepth g t (d+offset) e := by
  induction e generalizing s t d <;> simp only [scanDepth]
  case v x => exact h _ _
  case lam p b ih =>
    rw [ih (enter_shift h p (d+1)),show d+1+offset = d+offset+1 by omega]
  case obj ih => rw [ih h,show d+1+offset = d+offset+1 by omega]
  case cell i j => rw [i h,j h]
  case ap i j => rw [i h,j h,show d-1+offset = d+offset-1 by omega]

def Locals (s : Scope) (Γ : NewfoundJSON.Env) (ρ : Bridge.Env) : Prop :=
  ∀ x d, s x d = true → ∃ i, ρ x = .var i ∧ Γ i (-d) = true

def Globals (g : Known) (δ : Defs) : Prop :=
  ∀ x, g x = true → ∀ Γ k ρ, check Γ k (erase ρ (δ x)) = true

theorem under_append (xs ys ρ) :
    under (xs++ys) ρ = under xs (under ys ρ) := by
  induction xs <;> simp [under, *]

theorem extend_locals {s Γ ρ} (h : Locals s Γ ρ) (p d) :
    Locals (enter d p s) (extendB (-d) (shape p) Γ) (under (names p) ρ) := by
  induction p generalizing s Γ ρ with
  | nil => exact h
  | hi y =>
    intro x j e
    by_cases he : x = y
    · simp [enter,he] at e
      subst j
      exact ⟨0,by simp [names,under,he], by simp [extendB,shape,push]⟩
    · simp [enter,he] at e
      obtain ⟨i,eq,ok⟩ := h x j e
      exact ⟨i+1,by simp [names,under,he,eq,ren],ok⟩
  | lo y =>
    intro x j e
    by_cases he : x = y
    · exact ⟨0,by simp [names,under,he],rfl⟩
    · simp [enter,he] at e
      obtain ⟨i,eq,ok⟩ := h x j e
      exact ⟨i+1,by simp [names,under,he,eq,ren],ok⟩
  | cons p q i j =>
    rw [names,under_append]
    exact i (j h)

theorem scan_sound {δ g} (gs : Globals g δ) {s Γ ρ d e}
    (env : Locals s Γ ρ) (h : scanDepth g s d e = true) :
    check Γ (-d) (erase ρ (link δ e)) = true := by
  induction e generalizing s Γ ρ d <;> simp only [scanDepth, Bool.and_eq_true] at h
  case v x =>
    obtain ⟨i,e,ok⟩ := env x d h
    simp [link,erase,e,check,ok]
  case g x => exact gs x h _ _ _
  case ref => cases h
  case lit => rfl
  case fn => rfl
  case nil => rfl
  case lam p b ih =>
    simp only [link,erase,check]
    rw [show -d-1 = -(d+1) by omega]
    exact ih (extend_locals env p _) h.2
  case obj ih =>
    simp only [link,erase,obj,check]
    rw [show -d-1 = -(d+1) by omega]
    exact ih env h
  case cell i j =>
    simp only [link,erase,pair,check,Bool.and_eq_true]
    exact ⟨i env h.1,j env h.2⟩
  case ap i j =>
    simp only [link,erase,app,check,Bool.and_eq_true]
    rw [show -d+1 = -(d-1) by omega]
    exact ⟨i env h.1,j env h.2⟩

theorem typical_ambiguity {δ g e} (gs : Globals g δ)
    (h : scanDepth g blank 0 e = true) (Γ k ρ) :
    check Γ k (erase ρ (link δ e)) = true := by
  have eq := shift_depth (s := blank) (t := blank) (offset := -k)
    (fun _ _ => rfl) g 0 e
  rw [eq,Int.zero_add] at h
  have env : Locals blank Γ ρ := by intro x d z; cases z
  simpa only [Int.neg_neg] using scan_sound gs env h

def addName (g : Known) (x : String) : Known :=
  fun y => if x = y then true else g y

theorem more_globals {δ g e} (gs : Globals g δ)
    (h : scanDepth g blank 0 e = true) (x) :
    Globals (addName g x) (setDef δ x e) := by
  intro y hy Γ k ρ
  simp only [addName] at hy
  simp only [setDef]
  split
  · exact typical_ambiguity gs h _ _ _
  · split at hy
    · contradiction
    · exact gs _ hy _ _ _

def accepts (g : Known) : Bindings → E → Bool
  | [], e => scanDepth g blank 0 e
  | (x,t)::ds, e => (!g x) && scanDepth g blank 0 t && accepts (addName g x) ds e

theorem program_checked {g δ ds e} (gs : Globals g δ) (h : accepts g ds e = true) :
    checked (erase nilEnv (expand δ ds e)) = true := by
  induction ds generalizing g δ with
  | nil => exact typical_ambiguity gs h _ _ _
  | cons xy ds ih =>
    rcases xy with ⟨x,t⟩
    simp only [accepts,Bool.and_eq_true] at h
    exact ih (more_globals gs h.1.2 x) h.2

theorem initial_globals : Globals noNames emptyDefs := by
  intro x h
  cases h

/-- The checker suffices even for the top-level expressions *before*
they have a return value. Every possible successfully computed prefix
of the definitions gives rise to another safe frame. -/
inductive SafeProgram : Defs → Bindings → E → Prop where
  | done : CallsEnd (link σ e) → SafeProgram σ [] e
  | more : CallsEnd (link σ e) →
      (∀ v, Run .eval (link σ e) (link σ v) → SafeProgram (setDef σ x v) ds t) →
      SafeProgram σ ((x,e)::ds) t

theorem prefix_safe {g δ σ ds t} (gs : Globals g δ) (pr : Progress δ σ)
    (ok : accepts g ds t = true) : SafeProgram σ ds t := by
  have root : ∀ e, scanDepth g blank 0 e = true → CallsEnd (link σ e) := by
    intro e he
    have c : checked (erase nilEnv (link δ e)) = true := typical_ambiguity gs he _ _ _
    exact eval_accessible (safe ((link_steps pr e nilEnv).preserve
      (checked_normalisation c))) _ rfl
  induction ds generalizing g δ σ with
  | nil => exact .done (root _ ok)
  | cons entry ds ih =>
    rcases entry with ⟨x,e⟩
    simp only [accepts,Bool.and_eq_true] at ok
    refine .more (root _ ok.1.2) ?_
    intro v r
    have gs' := more_globals gs ok.1.2 x
    have pr' := extend_progress pr r x
    apply ih gs' pr' ok.2
    intro u hu
    have c : checked (erase nilEnv (link (setDef δ x e) u)) = true :=
      typical_ambiguity gs' hu _ _ _
    exact eval_accessible (safe ((link_steps pr' u nilEnv).preserve
      (checked_normalisation c))) _ rfl

theorem checked_calls {ds t} (h : accepts noNames ds t = true) :
    SafeProgram emptyDefs ds t :=
  prefix_safe initial_globals (fun _ _ => .refl) h

/-- The end-to-end statement at the level of named programs. -/
theorem checked_result {ds t r} (h : accepts noNames ds t = true)
    (run : Program emptyDefs ds t r) :
    Steps (erase nilEnv (expand emptyDefs ds t)) (erase nilEnv r) ∧
    Terminates (erase nilEnv r) :=
  ⟨correspondence run, result_normalises run (program_checked initial_globals h)⟩

#print axioms typical_ambiguity
#print axioms program_checked
#print axioms checked_calls
#print axioms checked_result
end Bridge
