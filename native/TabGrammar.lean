/-!
Application by juxtaposition. A column counts leading tabs, ignoring spaces.
Each leaf carries a complete token fragment (including a reduced group), and
each binder carries an ordinary NewfoundJSON pattern. No application marker,
root level, arity hint or end-of-body marker occurs in the input.

The declarative grammar is the graph of emit, in the printing direction.
parse_iff proves both directions for the executable stack parser.
-/
namespace Native.Layout

abbrev Ident := List String

inductive Term where
  | var (x : Ident)
  | lam (x : Ident) (body : Term)
  | app (fn arg : Term)
  deriving Repr, DecidableEq

inductive Line where
  | var (col : Int) (x : Ident)
  | lam (col : Int) (x : Ident)
  deriving Repr, DecidableEq

def Line.col : Line → Int
  | .var i _ | .lam i _ => i

/-- The proposed grammar, presented as a printer. -/
def emit (i : Int) : Term → List Line
  | .var x   => [.var i x]
  | .lam x b => .lam (i+1) x :: emit (i+1) b
  | .app f a => emit (i-1) f ++ emit i a

/-! ## A left-to-right parser

'openEnd' infers the outer level. 'expect i' instead asks for exactly
one term at level i. A binder frame waits for a body. An argument frame
stores an already read function. Its field i is the expected argument level.
'finished' is terminal. No transition is possible from it.
-/

inductive Stack where
  | openEnd
  | expect (i : Int)
  | finished (i : Int) (t : Term)
  | binder (i : Int) (x : Ident) (outer : Stack)
  | arg (i : Int) (f : Term) (outer : Stack)
  deriving Repr

/-- Insert a complete tree at level n. An outstanding frame at level i
holds the tree as a function if n < i, closes if n = i, and fails if n > i.
At the open outer boundary we can stop here or read another argument. -/
def close : Stack → Int → Term → Option Stack
  | .openEnd, n, t => some (.arg (n+1) t .openEnd)
  | .expect i, n, t =>
      if n < i then some (.arg (n+1) t (.expect i))
      else if n = i then some (.finished i t) else none
  | .finished .., _, _ => none
  | .binder i x s, n, t =>
      if n < i then some (.arg (n+1) t (.binder i x s))
      else if n = i then close s (i-1) (.lam x t) else none
  | .arg i f s, n, t =>
      if n < i then some (.arg (n+1) t (.arg i f s))
      else if n = i then close s i (.app f t) else none

def step (s : Stack) : Line → Option Stack
  | .var i x => close s i (.var x)
  | .lam i x =>
    match s with
    | .finished .. => none
    | _ => some (.binder i x s)

def run : Option Stack → List Line → Option Stack
  | s, [] => s
  | s, l :: ls => run (s.bind (fun a => step a l)) ls

theorem run_append (s : Option Stack) (xs ys : List Line) :
    run s (xs ++ ys) = run (run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

@[simp] theorem run_none (xs : List Line) : run none xs = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The current frame permits a head at level n, possibly needing arguments. -/
def Fits : Stack → Int → Prop
  | .openEnd, _ => True
  | .expect i, n | .binder i .., n | .arg i .., n => n ≤ i
  | .finished .., _ => False

theorem fits_lower {s : Stack} {n : Int} (h : Fits s n) : Fits s (n-1) := by
  cases s <;> simp_all [Fits] <;> omega

theorem open_arg {s : Stack} {n : Int} (h : Fits s n) (f : Term) :
    close s (n-1) f = some (.arg n f s) := by
  cases s <;> simp_all [Fits, close] <;> omega

theorem push_binder {s : Stack} {n : Int} (h : Fits s n) (x : Ident) :
    step s (.lam (n+1) x) = some (.binder (n+1) x s) := by
  cases s <;> simp_all [Fits, step]

/-- The central compositional invariant. It also covers the case where
the printed function itself starts with a lambda. -/
theorem run_emit (t : Term) (n : Int) (s : Stack) (h : Fits s n) :
    run (some s) (emit n t) = close s n t := by
  induction t generalizing n s with
  | var x => rfl
  | lam x b ih =>
    change run (step s (.lam (n+1) x)) (emit (n+1) b) = _
    rw [push_binder h]
    rw [ih (n+1) (.binder (n+1) x s) (by simp [Fits])]
    simp [close]
  | app f a ihf iha =>
    rw [emit, run_append, ihf _ _ (fits_lower h), open_arg h]
    rw [iha n (.arg n f s) (by simp [Fits])]
    simp [close]

/-! ## Soundness and unique decoding -/

/-- Reconstruct the prefix already consumed from the current stack. -/
def history : Stack → List Line
  | .openEnd | .expect _ => []
  | .finished n t => emit n t
  | .binder i x s => history s ++ [.lam i x]
  | .arg i f s => history s ++ emit (i-1) f

theorem history_close (s : Stack) (n : Int) (t : Term) (s' : Stack)
    (h : close s n t = some s') :
    history s' = history s ++ emit n t := by
  induction s generalizing n t with
  | openEnd =>
    simp [close] at h
    subst s'
    simp [history]
  | finished => simp [close] at h
  | expect i =>
    simp only [close] at h
    split at h
    · cases h
      simp [history]
    · split at h
      · subst n
        cases h
        simp [history]
      · contradiction
  | binder i x s ih =>
    simp only [close] at h
    split at h
    · cases h
      simp [history]
    · split at h
      · subst n
        rw [ih _ _ h]
        simp [history, emit]
      · contradiction
  | arg i f s ih =>
    simp only [close] at h
    split at h
    · cases h
      simp [history]
    · split at h
      · subst n
        rw [ih _ _ h]
        simp [history, emit]
      · contradiction

theorem history_step {s s' : Stack} {l : Line} (h : step s l = some s') :
    history s' = history s ++ [l] := by
  cases l with
  | var n x => exact history_close s n (.var x) s' h
  | lam n x =>
    cases s <;> simp [step] at h <;> subst s' <;> rfl

theorem history_run {s s' : Stack} {ls : List Line} (h : run (some s) ls = some s') :
    history s' = history s ++ ls := by
  induction ls generalizing s with
  | nil =>
    cases h
    simp
  | cons l ls ih =>
    change run (step s l) ls = some s' at h
    cases he : step s l with
    | none => simp [he] at h
    | some u =>
      rw [he] at h
      rw [ih h, history_step he]
      simp

/-- Read the entire input. The root column is an output. -/
def parse (ls : List Line) : Option (Int × Term) :=
  match run (some .openEnd) ls with
  | some (.arg i t .openEnd) => some (i-1, t)
  | _ => none

@[simp] theorem parse_emit (n : Int) (t : Term) :
    parse (emit n t) = some (n, t) := by
  unfold parse
  rw [run_emit t n .openEnd trivial]
  simp [close]

theorem parse_iff {ls : List Line} {n : Int} {t : Term} :
    parse ls = some (n, t) ↔ ls = emit n t := by
  constructor
  · unfold parse
    intro h
    split at h
    · rename_i i u hr
      cases h
      simpa [history] using (history_run hr).symm
    · contradiction
  · rintro rfl
    exact parse_emit n t

/-- No stratification hypothesis, supplied root column or end token is needed. -/
theorem unambiguous {m n : Int} {t u : Term} (h : emit m t = emit n u) :
    m = n ∧ t = u := by
  simpa using congrArg parse h

/-! ## Boundaries of inner lambdas -/

theorem run_expected (n : Int) (t : Term) :
    run (some (.expect n)) (emit n t) = some (.finished n t) := by
  rw [run_emit t n (.expect n) (by simp [Fits])]
  simp [close]

theorem terminal (n : Int) (t : Term) (l : Line) (ls : List Line) :
    run (some (.finished n t)) (l :: ls) = none := by
  cases l <;> simp [run, step, close, Option.bind, run_none]

/-- At any fixed expected level, the code of a term cannot be a proper
prefix of another code. This is the property needed at each binder. -/
theorem prefix_free {n : Int} {t u : Term} {tail : List Line}
    (h : emit n t ++ tail = emit n u) : tail = [] ∧ t = u := by
  have e := congrArg (run (some (.expect n))) h
  rw [run_append, run_expected, run_expected] at e
  cases tail with
  | nil => simpa [run] using e
  | cons l ls => rw [terminal] at e; contradiction

/-- Even with arbitrary text after a body, both the body and the remaining
input are forced. Here n is known from the binder's column. -/
theorem unique_boundary {n : Int} {t u : Term} {xs ys : List Line}
    (h : emit n t ++ xs = emit n u ++ ys) : t = u ∧ xs = ys := by
  rcases List.append_eq_append_iff.mp h with ⟨w, hw, hs⟩ | ⟨w, hw, hs⟩
  · have ⟨e, ht⟩ := prefix_free hw.symm
    subst w
    exact ⟨ht, hs⟩
  · have ⟨e, ht⟩ := prefix_free hw.symm
    subst w
    exact ⟨ht.symm, hs.symm⟩

#print axioms parse_iff
#print axioms unambiguous
#print axioms unique_boundary

end Native.Layout
