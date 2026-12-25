/- Compute the extrema at each use of a named global. The two specifications
   below are explicit linking and a recursive predicate on every tree node. -/
import Parser

namespace LevelSpan
open Bridge

abbrev Band := Int × Int
abbrev Cache := String → Band
def zero : Cache := fun _ => (0,0)

def down (b : Band) : Band := (min 0 (b.1-1), max 0 (b.2-1))
def combine (k : Int) (f a : Band) : Band :=
  (min 0 (min (f.1+k) a.1), max 0 (max (f.2+k) a.2))

def band (c : Cache) : E → Band
  | .g x => c x
  | .ref _ t => band c t
  | .lam _ b | .obj b => down (band c b)
  | .cell _ a b => combine 0 (band c a) (band c b)
  | .ap f a => combine 1 (band c f) (band c a)
  | _ => (0,0)

/-- Transparent reference wrappers contribute the same position as their child. -/
def inside (l h : Int) (k : Int) : E → Prop
  | .ref _ t => inside l h k t
  | .lam _ b | .obj b => l ≤ k ∧ k ≤ h ∧ inside l h (k-1) b
  | .cell _ a b => l ≤ k ∧ k ≤ h ∧ inside l h k a ∧ inside l h k b
  | .ap f a => l ≤ k ∧ k ≤ h ∧ inside l h (k+1) f ∧ inside l h k a
  | _ => l ≤ k ∧ k ≤ h

theorem exact_bounds (e : E) (l h k : Int) :
    inside l h k e ↔ l ≤ k + (band zero e).1 ∧ k + (band zero e).2 ≤ h := by
  induction e generalizing k <;> simp only [inside, band, *]
  all_goals simp [combine,down,zero] <;> omega

def agrees (c : Cache) (d : Defs) : Prop := ∀ x, c x = band zero (d x)

theorem link_eq {c : Cache} {d : Defs} (ok : agrees c d) (e : E) :
    band c e = band zero (link d e) := by
  unfold agrees at ok
  induction e <;> simp [link, band, ok, *]

def width (b : Band) : Nat := (b.2-b.1).toNat

def fast (c : Cache) : Bindings → E → Nat
  | [], t => width (band c t)
  | (x,e)::ds, t =>
    let b := band c e
    max (width b) (fast (fun y => if x = y then b else c y) ds t)

def expanded (d : Defs) : Bindings → E → Nat
  | [], t => width (band zero (link d t))
  | (x,e)::ds, t =>
    max (width (band zero (link d e))) (expanded (setDef d x e) ds t)

theorem cache_eq {c : Cache} {d : Defs} (ok : agrees c d) (ds : Bindings) (t : E) :
    fast c ds t = expanded d ds t := by
  induction ds generalizing c d with
  | nil => simp [fast, expanded, link_eq ok]
  | cons p ds ih =>
    obtain ⟨x,e⟩ := p
    simp only [fast, expanded, link_eq ok]
    congr 1
    apply ih
    intro y
    by_cases h : x = y <;> simp [setDef,h,ok y]

theorem program_eq (ds : Bindings) (t : E) :
    fast zero ds t = expanded emptyDefs ds t :=
  cache_eq (c := zero) (d := emptyDefs) (fun _ => rfl) ds t

end LevelSpan

/-- Input files are programs already checked for scope and stratification.
    Bare globals such as the data parameter INPUT default to level zero
    relative to the occurrence. This driver only measures syntax. -/
def main (files : List String) : IO Unit := do
  for path in files do
    match Native.Text.parse (← IO.FS.readFile path) with
    | .error msg => throw (IO.userError s!"{path}: {msg}")
    | .ok (ds,t) => IO.println (LevelSpan.fast LevelSpan.zero ds t)
