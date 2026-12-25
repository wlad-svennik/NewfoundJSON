/- The exact native expansion of {e}, including its dynamic guard. -/
import Blocks
import Scope
namespace Hierarchy
open Bridge Phase Native.Text LevelSpan NewfoundJSON.Language

/-- Only e is checked one level deeper. The synthetic local cannot
    capture anything in e, which is outside the lambda's scope. -/
theorem promote_check (g s d e) :
    scanDepth g s d (promote e) = scanDepth g s (d+1) e := by
  simp [promote,scanDepth,names,enter]

theorem promote_regular (e) : Regular (promote e) ↔ Regular e := by
  simp [promote,Regular]

/-- The field and the projection require one level on either side. -/
theorem promote_levels (δ lo hi e) :
    withinBand δ lo hi (promote e) ↔
      lo ≤ -1 ∧ 1 ≤ hi ∧ withinBand δ (lo+1) (hi+1) e := by
  simp only [withinBand,promote,band,combine,down]
  omega

theorem promote_normalises {e} (sc : scanDepth noNames blank 1 e = true) :
    Terminates (erase nilEnv (link emptyDefs (promote e))) := by
  have h : scanDepth noNames blank 0 (promote e) = true :=
    (promote_check ..).trans sc
  apply checked_normalisation
  exact typical_ambiguity initial_globals h _ _ _

theorem link_promote (δ e) : link δ (promote e) = promote (link δ e) := rfl

theorem replace_promote (d e) : replace d (promote e) = promote (replace d e) := by
  simp [promote,replace,hide,names]

private theorem pure_eval {v} (p : pureJSON v = true) :
    inScope [] v = true ∧ Run eval v v := by
  induction v <;> simp [pureJSON] at p
  case cell a b =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨(a p.1).1,(b p.2).1⟩,.cell (a p.1).2 (b p.2).2⟩
  case obj a => exact ⟨(a p).1,.object (a p).2⟩
  case lit => exact ⟨rfl,.literal⟩
  case nil => exact ⟨rfl,.nil⟩

private theorem unbox {x v w} (p : pureJSON x = true)
    (t : T eval (.ap (.obj (.cell (some "") x .nil)) (.lit "str" "")) v w) : v = x := by
  generalize arg : E.lit "str" "" = key at t
  cases t with
  | lazy _ t => cases t
  | strict f a r =>
    obtain rfl := ((pure_val (v:=.obj (.cell (some "") x .nil))
      (by simp [pureJSON,p])).again f).1
    subst key
    cases a
    generalize eq : E.cell (some "") x .nil = fs at r
    cases r with
    | @lookup _ xs _ m =>
      cases xs with
      | nil => contradiction
      | cons z zs =>
        cases z
        cases zs <;> simp [fields] at eq
        obtain ⟨rfl,rfl⟩ := eq
        simpa [findLast] using m.symm

/-- The wrapper succeeds exactly when e evaluates to pure data, returning
    that very value. This covers impure values at arbitrary nesting depth. -/
theorem promote_iff {e v} :
    Run eval (promote e) v ↔ Run eval e v ∧ pureJSON v = true := by
  constructor
  · intro h
    obtain ⟨_,t⟩ := measure h
    unfold promote at t
    generalize arg : E.obj (.cell (some "") e .nil) = box at t
    cases t with
    | lazy _ t => cases t
    | strict f a r =>
      cases f
      subst box
      cases a with | object a =>
      cases a with | cell x y =>
      cases y
      cases r with | beta m t =>
      simp [bindArgs,pureJSON] at m
      obtain ⟨⟨_,p⟩,rfl⟩ := m
      obtain rfl := unbox p t
      exact ⟨x.erase,p⟩
  · rintro ⟨h,p⟩
    obtain ⟨s,r⟩ := pure_eval p
    refine .strict .lambda (.object (.cell h .nil)) (.beta
      (bs:=[("",.obj (.cell (some "") v .nil))]) ?_ ?_)
    · simp [bindArgs,inScope,pureJSON,s,p]
    · exact .strict (.object (.cell r .nil)) .literal
        (.lookup (xs:=[("",v)]) (fb:=none) rfl)

/-- A full Filter has exactly the same levels as the corresponding Map.
    This equality includes the cached intervals of all globals. -/
theorem filter_levels (δ f a) :
    band δ (.ap (.ap (.fn "Filter") f) a) =
      band δ (.ap (.ap (.fn "Map") f) a) := rfl

theorem filter_check (g s d f a) :
    scanDepth g s d (.ap (.ap (.fn "Filter") f) a) = true ↔
      scanDepth g s (d-1) f = true ∧ scanDepth g s d a = true := by
  simp [scanDepth]

theorem filter_normalises {f a} (hf : scanDepth noNames blank (-1) f = true)
    (ha : scanDepth noNames blank 0 a = true) :
    Terminates (erase nilEnv (link emptyDefs (.ap (.ap (.fn "Filter") f) a))) := by
  apply checked_normalisation
  exact typical_ambiguity initial_globals ((filter_check ..).mpr ⟨hf,ha⟩) _ _ _

#print axioms filter_normalises
#print axioms partial_filter
#print axioms promote_normalises
#print axioms promote_iff
#print axioms promote_levels
end Hierarchy
