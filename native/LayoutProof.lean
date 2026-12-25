import Layout

/-!
Scope, independently of static purity or successful execution. The source
judgement uses the declarative layout rules in Layout and the lexical
binding rules below. In particular this does not assume a successful run,
a depth certificate, or termination of any subexpression.
-/
namespace Native.Layout
open Bridge NewfoundJSON.Language

/-- Names are qualified by the reader. A high binder enters just its own
    column; a low binder is visible at every column. Inline punctuation
    carries the same shifts as in the layout grammar. -/
inductive Scoped (g : Known) : Scope → Int → E → Prop where
  | localName : s x d = true → Scoped g s d (.v x)
  | globalName : g x = true → Scoped g s d (.g x)
  | literal : Scoped g s d (.lit k v)
  | primitive : Scoped g s d (.fn x)
  | nil : Scoped g s d .nil
  | lambda : (names p).Nodup →
      Scoped g (enter (d+1) p s) (d+1) b → Scoped g s d (.lam p b)
  | object : Scoped g s (d+1) a → Scoped g s d (.obj a)
  | cell : Scoped g s d x → Scoped g s d xs → Scoped g s d (.cell k x xs)
  | application : Scoped g s (d-1) f → Scoped g s d a → Scoped g s d (.ap f a)

inductive InOrder : Known → Bindings → E → Prop where
  | result : Scoped g blank 0 e → InOrder g [] e
  | define : g x = false → Scoped g blank 0 rhs → InOrder (addName g x) ds e →
      InOrder g ((x,rhs)::ds) e

def WellScoped (src : String) (ds : Bindings) (e : E) : Prop :=
  (∃ ts, Parses src ts ds e) ∧ InOrder noNames ds e

theorem scan_iff {g s d t} : scanDepth g s d t = true ↔ Scoped g s d t := by
  constructor
  · induction t generalizing s d <;> simp only [scanDepth, Bool.and_eq_true,
      decide_eq_true_eq] <;> intro h
    case v => exact .localName h
    case g => exact .globalName h
    case ref => contradiction
    case lit => exact .literal
    case fn => exact .primitive
    case nil => exact .nil
    case lam ih => exact .lambda h.1 (ih h.2)
    case obj ih => exact .object (ih h)
    case cell i j => exact .cell (i h.1) (j h.2)
    case ap i j => exact .application (i h.1) (j h.2)
  · intro h
    induction h <;> simp [scanDepth, *]

theorem accepts_iff {g ds e} : accepts g ds e = true ↔ InOrder g ds e := by
  constructor
  · induction ds generalizing g with
    | nil => exact fun h => .result (scan_iff.mp h)
    | cons a ds ih =>
      rcases a with ⟨x,t⟩
      simp only [accepts, Bool.and_eq_true, Bool.not_eq_true']
      exact fun h => .define h.1.1 (scan_iff.mp h.1.2) (ih h.2)
  · intro h
    induction h with
    | result ht => exact scan_iff.mpr ht
    | define hx ht _ ih => simp [accepts,hx,scan_iff.mpr ht,ih]

/-- Check the entire derivation before any static purity test. -/
def checkSource (src : String) : Except String (Tokens × Bindings × E) :=
  match readProgram src with
  | .error msg => .error msg
  | .ok (ts,ds,t) =>
    if accepts noNames ds t then .ok (ts,ds,t)
    else .error "unbound name, duplicate binding or tab level mismatch"

theorem checkSource_iff {src ts ds e} :
    checkSource src = .ok (ts,ds,e) ↔ Parses src ts ds e ∧ InOrder noNames ds e := by
  unfold checkSource
  rw [← read_iff, ← accepts_iff]
  split
  · simp_all
  · rename_i ts' ds' e' hr
    rw [hr]
    constructor
    · split
      · rename_i ok; intro h; cases h; exact ⟨rfl,ok⟩
      · intro h; contradiction
    · rintro ⟨h,ok⟩; cases h; rw [if_pos ok]

/-- Unused definitions are evaluated too. Record accessibility for each
    linked right-hand side, as well as for the expanded final expression. -/
def AllSN (δ : Defs) : Bindings → E → Prop
  | [], e => Terminates (erase nilEnv (link δ e))
  | (x,t)::ds, e =>
    Terminates (erase nilEnv (link δ t)) ∧ AllSN (setDef δ x t) ds e

theorem all_normalise {g δ ds e} (globals : Globals g δ)
    (h : InOrder g ds e) : AllSN δ ds e := by
  induction h generalizing δ with
  | result ht =>
    exact checked_normalisation (typical_ambiguity globals (scan_iff.mpr ht) _ _ _)
  | define _ ht _ ih =>
    have h := scan_iff.mpr ht
    exact ⟨checked_normalisation (typical_ambiguity globals h _ _ _),
           ih (more_globals globals h _)⟩

theorem strong_normalisation {src ds e} (h : WellScoped src ds e) :
    AllSN emptyDefs ds e ∧ Terminates (erase nilEnv (expand emptyDefs ds e)) ∧
      SafeProgram emptyDefs ds e := by
  have a := accepts_iff.mpr h.2
  exact ⟨all_normalise initial_globals h.2,
    checked_normalisation (program_checked initial_globals a), checked_calls a⟩

theorem no_infinite_reduction {src ds e} (h : WellScoped src ds e) :
    ¬ ∃ f : Nat → NewfoundJSON.Tm, f 0 = erase nilEnv (expand emptyDefs ds e) ∧
      ∀ i, Reduce (f i) (f (i+1)) :=
  NewfoundJSON.Language.no_infinite_reduction
    (program_checked initial_globals (accepts_iff.mpr h.2))

theorem checked_source_normalises {src ts ds t} (ok : checkSource src = .ok (ts,ds,t)) :
    AllSN emptyDefs ds t ∧ Terminates (erase nilEnv (expand emptyDefs ds t)) ∧
      SafeProgram emptyDefs ds t :=
  let h := checkSource_iff.mp ok
  strong_normalisation (src := src) ⟨⟨ts,h.1⟩,h.2⟩

#print axioms checkSource_iff
#print axioms strong_normalisation
#print axioms checked_source_normalises
#print axioms no_infinite_reduction

end Native.Layout
