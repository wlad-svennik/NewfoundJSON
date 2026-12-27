/- Executable global bindings with a checked one-layer flatten. -/
import FlattenSafety
namespace Native.Flatten
open Bridge NewfoundJSON.Language

/-- Validate the rows before constructing the result. Accumulate the
    list in reverse so a wide outer array uses constant stack space. -/
def rowsLoop (all xs : List E) (acc : List (List E))
    (inv : all = acc.reverse.map arr ++ xs) :
    Option {rs : List (List E) // all = rs.map arr} :=
  match xs with
  | [] => some ⟨acc.reverse,by simpa using inv⟩
  | x::tail =>
    match asArray x with
    | none => none
    | some ⟨r,h⟩ => rowsLoop all tail (r::acc) (by simpa [h] using inv)

def finish (c : Bool) (v : E) : Except String {u : E // Post c v u} :=
  match c with
  | false => .ok ⟨v,.keep⟩
  | true => do
    let some ⟨xs,h⟩ := asArray v | throw "Flatten expects an array of arrays"
    let some ⟨rs,l⟩ := rowsLoop xs xs [] rfl | throw "Flatten expects an array of arrays"
    return ⟨arr rs.flatten,by rw [h,l];exact .flat rs⟩

private theorem arrayLoop_arr (source : E) (xs acc : List E) (inv) :
    arrayLoop source (arr xs) acc inv =
      some ⟨acc.reverse ++ xs,inv xs rfl⟩ := by
  induction xs generalizing acc with
  | nil => simp [arr,arrayLoop]
  | cons x xs ih =>
    change arrayLoop source (.cell none x (arr xs)) acc inv = _
    rw [arrayLoop,ih]
    simp

private theorem asArray_arr (xs : List E) : asArray (arr xs) = some ⟨xs,rfl⟩ := by
  rw [asArray,arrayLoop_arr]
  rfl

private theorem rowsLoop_arr (all : List E) (rs acc : List (List E)) (inv) :
    rowsLoop all (rs.map arr) acc inv =
      some ⟨acc.reverse ++ rs,by simpa using inv⟩ := by
  induction rs generalizing acc with
  | nil => simp [rowsLoop]
  | cons x xs ih =>
    simp only [List.map_cons,rowsLoop,asArray_arr]
    rw [ih]
    simp

/-- Every valid input returns all its entries in row-major order,
    including empty rows and higher-order values. -/
theorem finish_flat (rs : List (List E)) :
    finish true (arr (rs.map arr)) = .ok ⟨arr rs.flatten,.flat rs⟩ := by
  simp only [finish,asArray_arr,rowsLoop_arr]
  rfl

theorem finish_complete {c v u} (h : Post c v u) : finish c v = .ok ⟨u,h⟩ := by
  cases h with
  | keep => rfl
  | flat rs => exact finish_flat rs

/-- The shape check fails precisely when no representation by rows exists. -/
theorem finish_error_iff (v : E) :
    finish true v = .error "Flatten expects an array of arrays" ↔
      ¬ ∃ rs : List (List E), v = arr (rs.map arr) := by
  constructor
  · rintro h ⟨rs,rfl⟩
    rw [finish_flat] at h
    contradiction
  · intro bad
    rw [finish]
    split
    · split
      · rename_i rs l _
        exact (bad ⟨rs,Eq.trans (by assumption) (congrArg arr l)⟩).elim
      · rfl
    · rfl

/-- Use the existing engine for every expression, including the argument
    of a marked binding. No caller can install a new local operation. -/
def execute (σ : Defs) (ds : Decls) (t : E) {g}
    (gs : ReadyGlobals g σ) (ok : accepts g (source ds) t = true) :
    Except String {v : E // Exec σ ds t v} :=
  match ds with
  | [] => do
    let ⟨v,r⟩ ← evaluate ⟨link σ t,(checked_root gs ok).calls_end⟩
    return ⟨v,.done r⟩
  | (x,c,e)::rest => do
    have he : scanDepth g blank 0 e = true ∧ accepts (addName g x) (source rest) t = true := by
      simp only [source,accepts,Bool.and_eq_true] at ok
      exact ⟨unwrapped ok.1.2,ok.2⟩
    have ready := checked_root gs he.1
    let ⟨v,r⟩ ← evaluate ⟨link σ e,ready.calls_end⟩
    let ⟨u,p⟩ ← finish c v
    let ⟨a,b⟩ ← execute (save σ x u) rest t (gs.save x (p.reusable (ready.run r))) he.2
    return ⟨a,.more r p b⟩

abbrev Semantics (ds : Bindings) (t v : E) :=
  Exec emptyDefs (decls ds t) (result t) v

/-- Programs without Flatten still execute on the original verified path.
    This also keeps the restricted duplication-depth checker aligned. -/
def run (ds : Bindings) (t : E) : Except String E :=
  if placed ds t then
    if enabled ds t then
      if ok : accepts noNames (source (decls ds t)) (result t) = true then
        match execute emptyDefs (decls ds t) (result t) empty_ready ok with
        | .ok v => .ok v.val
        | .error msg => .error msg
      else .error "level clash, duplicate name or undefined variable"
    else Native.run ds t
  else .error placementError

theorem run_plain {ds t} (p : placed ds t = true) (a : enabled ds t = false) :
    run ds t = Native.run ds t := by simp [run,p,a]

theorem original_scope {ds t g} (h : accepts g (source (decls ds t)) (result t) = true) :
    accepts g ds t = true := by
  rw [recover] at h
  induction ds generalizing g with
  | nil =>
    simp only [List.nil_append,result] at h
    split at h
    · simp only [accepts,Bool.and_eq_true] at h; exact h.1.2
    · exact h
  | cons d ds ih =>
    obtain ⟨x,e⟩ := d
    simp only [List.cons_append,accepts,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,ih h.2⟩

theorem embed {σ ds t v} (r : Native.Exec σ ds t v) (a : enabled ds t = false) :
    Exec σ (decls ds t) (result t) v := by
  induction r with
  | done u =>
    rw [enabled] at a
    simp only [decls,result,a,Bool.false_eq_true,if_false]
    exact .done u
  | @more σ e v x ds t w u _ ih =>
    simp only [enabled,Bool.or_eq_false_iff] at a
    have he : splitRoot e = (false,e) := by
      have p := a.1
      rw [splitRoot.eq_def] at p ⊢
      split at p <;> simp_all
    rw [decls,he]
    exact .more u .keep (ih a.2)

theorem run_sound {ds t v} (h : run ds t = .ok v) :
    accepts noNames ds t = true ∧ placed ds t = true ∧ Semantics ds t v ∧
    Terminates (erase nilEnv v) := by
  unfold run at h
  split at h
  case isFalse => contradiction
  rename_i p
  split at h
  · split at h
    case isFalse => contradiction
    rename_i ok
    split at h
    · rename_i val _
      injection h with eq
      subst v
      exact ⟨original_scope ok,p,val.property,checked_result ok val.property⟩
    · contradiction
  · rename_i off
    obtain ⟨ok,r,_,sn⟩ := Native.run_sound h
    exact ⟨ok,p,embed r (by simpa using off),sn⟩

#print axioms finish
#print axioms finish_flat
#print axioms finish_complete
#print axioms finish_error_iff
#print axioms run_sound
end Native.Flatten
