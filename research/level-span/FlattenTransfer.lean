/- The native semantics and the level-span model agree on the entire
   sequence of evaluated declarations, including the stored values. -/
import Main
import FlattenHierarchy

namespace Hierarchy.SafeFlatten
open Bridge NewfoundJSON.Language

theorem source_eq (ds : Decls) : Native.Flatten.source ds = source ds := by
  induction ds with
  | nil => rfl
  | cons entry ds ih =>
    obtain ⟨x,c,e⟩ := entry
    rw [Native.Flatten.source,source,ih]
    rfl

theorem post_counted {c v u} : Native.Flatten.Post c v u ↔ ∃ w, Post c v u w := by
  constructor
  · intro p
    cases p with
    | keep => exact ⟨_,.keep⟩
    | flat rows => exact ⟨_,.flat rows⟩
  · rintro ⟨_,p⟩
    cases p with
    | keep => exact .keep
    | flat rows => exact .flat rows

/-- Counting changes no input, stored global, evaluated result or choice
    of branch. Neither side assumes a bound on intermediate array length. -/
theorem counted {σ ds t v} : Native.Flatten.Exec σ ds t v ↔ ∃ w, Exec σ ds t v w := by
  constructor
  · intro h
    induction h with
    | done r =>
      obtain ⟨_,u⟩ := measure r
      exact ⟨_,.done u⟩
    | more r p _ ih =>
      obtain ⟨_,u⟩ := measure r
      obtain ⟨_,q⟩ := post_counted.mp p
      obtain ⟨_,z⟩ := ih
      exact ⟨_,.more u q z⟩
  · rintro ⟨_,h⟩
    induction h with
    | done r => exact .done r.erase
    | more r p _ ih => exact .more r.erase (post_counted.mpr ⟨_,p⟩) ih

theorem input_ready {x} (p : pureJSON x = true) : Native.Flatten.ReadyGlobals known (initial x) :=
  Native.Flatten.empty_ready.save "INPUT" (.data p)

/-- Set the initial cache to the external input. As in the native theorem,
    no successful run or regularity hypothesis is needed for this result. -/
theorem checked_calls {x ds t} (p : pureJSON x = true)
    (h : accepts known (source ds) t = true) : Native.Flatten.SafeProgram (initial x) ds t :=
  Native.Flatten.prefix_safe (input_ready p) (by rw [source_eq]; exact h)

theorem checked_result {x ds t v w} (p : pureJSON x = true)
    (h : accepts known (source ds) t = true) (tr : Exec (initial x) ds t v w) :
    Terminates (erase nilEnv v) :=
  (Native.Flatten.result_reusable (input_ready p) (by rw [source_eq]; exact h)
    (counted.mpr ⟨_,tr⟩)).normalises

open LevelSpan

/-- A terminal Flatten is lowered to one synthetic global and its lookup.
    The lookup's interval is exactly the cached interval of that global. -/
theorem fast_decls (δ : Cache) (ds : Bindings) (t : E) :
    fast δ (source (Native.Flatten.decls ds t)) (Native.Flatten.result t) = fast δ ds t := by
  rw [← source_eq,Native.Flatten.recover]
  induction ds generalizing δ with
  | nil =>
    simp only [List.nil_append,Native.Flatten.result]
    split
    · simp [fast,band]
    · rfl
  | cons d ds ih =>
    obtain ⟨x,e⟩ := d
    simp only [List.cons_append,fast,ih]

theorem regular_decls (ds : Bindings) (t : E) :
    regular (source (Native.Flatten.decls ds t)) (Native.Flatten.result t) ↔ regular ds t := by
  rw [← source_eq,Native.Flatten.recover]
  induction ds with
  | nil =>
    simp only [List.nil_append,Native.Flatten.result]
    split
    · simp only [regular,Regular,and_true]
    · rfl
  | cons d ds ih =>
    obtain ⟨x,e⟩ := d
    simp only [List.cons_append,regular,ih]

/-- Provided the empty name is fresh, lowering checks exactly the original
    program. The separate check on where Flatten may occur is unchanged. -/
theorem accepts_decls {g : Known} (hg : g "" = false) {ds : Bindings}
    (fresh : ∀ z ∈ ds, z.1 ≠ "") (t : E) :
    accepts g (Native.Flatten.source (Native.Flatten.decls ds t)) (Native.Flatten.result t) =
      accepts g ds t := by
  rw [Native.Flatten.recover]
  induction ds generalizing g with
  | nil =>
    simp only [List.nil_append,Native.Flatten.result]
    split
    · simp [accepts,hg,scanDepth,addName]
    · rfl
  | cons d ds ih =>
    obtain ⟨x,e⟩ := d
    have hx : x ≠ "" := fresh (x,e) (.head _)
    have hz : addName g x "" = false := by simp [addName,hx,hg]
    simp only [List.cons_append,accepts,ih hz (fun z h => fresh z (.tail _ h))]

private theorem plain_input {x} (p : pureJSON x = true) :
    Native.Flatten.splitRoot x = (false,x) := by
  cases x <;> first | rfl | contradiction

private theorem link_input {x} (p : pureJSON x = true) : link emptyDefs x = x := by
  induction x <;> simp [pureJSON] at p
  case cell l r => rw [link,l p.1,r p.2]
  case obj l => rw [link,l p]
  all_goals rfl

/-- Remove the leading data binding. It never counts as a flatten. -/
theorem bind_input {ds t x v} (p : pureJSON x = true)
    (r : Native.Flatten.Exec emptyDefs (Native.Flatten.decls (("INPUT",x)::ds) t)
      (Native.Flatten.result t) v) :
    Native.Flatten.Exec (initial x) (Native.Flatten.decls ds t) (Native.Flatten.result t) v := by
  rw [Native.Flatten.decls,plain_input p] at r
  cases r with
  | more u post e =>
    rw [link_input p] at u
    obtain ⟨_,s⟩ := measure u
    obtain rfl := ((pure_val p).again s).1
    cases post
    exact e

/-- Measure at the original source span and count a terminal wrapper once.
    The input binding itself is outside the measured transformation. -/
def Bound (ds : Bindings) (t : E) (p : Nat → Nat) (k : Nat) (x v : E) : Prop :=
  ∃ w, Exec (initial x) (Native.Flatten.decls ds t) (Native.Flatten.result t) v w ∧
    let b := tower (fast zero ds t - 1) (p (sz x))
    ar v ≤ (sz x + k) ^ (2 ^ count (Native.Flatten.decls ds t)) ∧ sz v ≤ b ∧ w ≤ b

theorem native_bound {ds t}
    (sc : accepts known (Native.Flatten.source (Native.Flatten.decls ds t))
      (Native.Flatten.result t) = true) (rg : regular ds t) :
    ∃ p k, Poly p ∧ ∀ {x v}, pureJSON x = true →
      Native.Flatten.Semantics (("INPUT",x)::ds) t v → Bound ds t p k x v := by
  rw [source_eq] at sc
  have reg := (regular_decls ds t).mpr rg
  obtain ⟨p,_,pp,_,b⟩ := span_upper sc reg
  obtain ⟨k,a⟩ := arity sc reg
  refine ⟨p,k,pp,?_⟩
  intro x v u r
  obtain ⟨w,tr⟩ := counted.mp (bind_input u r)
  have size := b u tr
  rw [fast_decls] at size
  exact ⟨w,tr,a u tr,size.2⟩

private theorem terminal_off {ds t} (h : Native.Flatten.enabled ds t = false) :
    (Native.Flatten.splitRoot t).1 = false := by
  induction ds with
  | nil => exact h
  | cons z ds ih =>
    obtain ⟨x,e⟩ := z
    rw [Native.Flatten.enabled,Bool.or_eq_false_iff] at h
    exact ih h.2

/-- The executable checks the lowered program on the new path. The old
    path has no synthetic final declaration, so its check is identical. -/
private theorem run_checked {ds t v} (r : Native.Flatten.run ds t = .ok v) :
    accepts noNames (Native.Flatten.source (Native.Flatten.decls ds t))
      (Native.Flatten.result t) = true := by
  unfold Native.Flatten.run at r
  split at r
  case isFalse => contradiction
  split at r
  · split at r
    · assumption
    · contradiction
  · rename_i off
    have q := terminal_off (show Native.Flatten.enabled ds t = false by simpa using off)
    rw [Native.Flatten.recover]
    simpa [Native.Flatten.result,q] using (Native.run_sound r).1

/-- Successful executable runs already include the required scope check.
    No additional hypothesis about reserved identifier names is needed. -/
theorem executable_bound {ds t} (rg : regular ds t) :
    ∃ p k, Poly p ∧ ∀ {x v}, pureJSON x = true →
      Native.Flatten.run (("INPUT",x)::ds) t = .ok v → Bound ds t p k x v := by
  by_cases sc : accepts known (Native.Flatten.source (Native.Flatten.decls ds t))
      (Native.Flatten.result t) = true
  · obtain ⟨p,k,pp,b⟩ := native_bound sc rg
    exact ⟨p,k,pp,fun a r => b a (Native.Flatten.run_sound r).2.2.1⟩
  · refine ⟨_,0,.const 0,?_⟩
    intro x v a r
    have u := run_checked r
    rw [Native.Flatten.decls,plain_input a,Native.Flatten.source,accepts,Bool.and_eq_true] at u
    exact (sc u.2).elim

/-- The constants depend only on the fixed tail of the parsed program.
    No precondition on the input's source spelling or purity checker. -/
theorem text_bound {ds t} (rg : regular ds t) :
    ∃ p k, Poly p ∧ ∀ {src x v}, pureJSON x = true →
      Native.Text.parse src = .ok (("INPUT",x)::ds,t) →
      Native.evalText src = .ok v → Bound ds t p k x v := by
  obtain ⟨p,k,pp,b⟩ := executable_bound rg
  refine ⟨p,k,pp,?_⟩
  intro src x v data parsed run
  rw [Native.evalText,parsed] at run
  dsimp only at run
  split at run
  · contradiction
  · exact b data run

#print axioms text_bound
#print axioms counted
#print axioms checked_calls
#print axioms checked_result
#print axioms accepts_decls
#print axioms fast_decls
#print axioms native_bound
#print axioms executable_bound
end Hierarchy.SafeFlatten
