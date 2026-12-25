import Lookup
import Primitives
import Footprint

namespace Wire
open Bridge Native

/-- Successive substitutions of data coincide with simultaneous substitution.
    The argument cannot capture the other binder, even under a shadow. -/
theorem replace_data_pair (e : E) (d q : Dict)
    (pure : ∀ x v, d x = some v → pureJSON v = true) :
    replace q (replace d e) = replace (fun x => (d x).or (q x)) e := by
  induction e generalizing d q <;> simp only [replace]
  case v x =>
    cases eq : d x with
    | none => rfl
    | some v => exact data_replace (pure x v eq) q
  case lam p b ih =>
    rw [ih _ _ (by intro x v h; unfold hide at h; split at h <;> first | contradiction | exact pure x v h)]
    have eq : (fun x => (hide (names p) d x).or (hide (names p) q x)) =
        hide (names p) (fun x => (d x).or (q x)) := by
      funext x; unfold hide; split <;> rfl
    rw [eq]
  case ref i | obj i => rw [i d q pure]
  case cell i j | ap i j => rw [i d q pure,j d q pure]

def instantiate (p : P) (b arg : A) : Option A :=
  match p,arg with
  | .lo x, _ | .hi x, _ => some (sub x arg b)
  | .cons (.lo x) (.cons (.lo y) .nil), .data (.cell none s (.cell none t .nil)) =>
    some (sub y (.data t) (sub x (.data s) b))
  | _,_ => none

theorem instantiate_ok {b e arg v p bs z} (hb : Rep b e) (ha : Rep arg v)
    (ok : instantiate p b arg = some z) (m : bindArgs p v = some bs) :
    Rep z (replace (dict bs) e) := by
  unfold instantiate at ok
  split at ok <;> try contradiction
  · cases ok; rw [bindArgs] at m; split at m <;> try contradiction
    cases m; exact subst_ok hb ha _
  · cases ok; rw [bindArgs] at m; split at m <;> try contradiction
    cases m; exact subst_ok hb ha _
  · rename_i x y s t
    cases ok
    obtain ⟨u,w,rfl,hu,hw⟩ := pair_ok (p:=(s,t)) rfl ha.info
    change bindArgs _ (.cell none u (.cell none w .nil)) = _ at m
    simp only [bindArgs, bind, Option.bind_eq_some,Option.pure_def,Option.some.injEq] at m
    split at m <;> simp only [Option.some.injEq,reduceCtorEq,exists_false,
      false_and,exists_const] at m <;> try contradiction
    split at m <;> simp at m <;> try contradiction
    subst bs
    have eq : dict [(x,u),(y,w)] = fun n => (dict [(x,u)] n).or (dict [(y,w)] n) := by
      funext n; exact dict_append [(x,u)] [(y,w)] _
    rw [eq,← replace_data_pair]
    · exact subst_ok (subst_ok hb (.data hu) _) (.data hw) _
    · intro k v h
      simp [dict] at h
      cases h.2
      exact hu.pure

namespace Cost
abbrev Estimate := A × B
abbrev Model := A → Option Estimate

def bodyPrice (model : Model) (p : P) (b a : A) : Option Estimate := do
  let body ← instantiate p b a
  let ub ← footprint b
  let ua ← footprint a
  let z ← model body
  return (z.1, .plus (.plus ub ua) z.2)

end Cost

def joinShape (s t : S) : S :=
  let b := B.peak (width s) (width t)
  if Arith.integer s && Arith.integer t then .atom true b else .cap b

theorem either_ok {s t v} (h : Fits s v ∨ Fits t v) : Fits (joinShape s t) v := by
  have le : measure v ≤ (B.peak (width s) (width t)).val := by
    cases h with
    | inl p => exact Nat.le_trans (bounds p false false) (Nat.le_max_left ..)
    | inr p => exact Nat.le_trans (bounds p false false) (Nat.le_max_right ..)
  unfold joinShape; dsimp only; split
  · rename_i i
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp i
    exact int_fit (h.elim (fun p => Arith.known p a) (fun p => Arith.known p b)) le
  · rw [Fits]; exact ⟨h.elim Fits.pure Fits.pure,le⟩


theorem arr_inj {xs ys : List E} (h : arr xs = arr ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases h; rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      change E.cell none x (arr xs) = E.cell none y (arr ys) at h
      injection h with _ hx ht
      rw [hx,ih ht]


namespace Fold
/-- Forget the internal structure of composite accumulators between steps.
    Otherwise even the symbolic tree for [a,a] can grow exponentially. -/
def summary (s : S) : S :=
  let b := B.num (width s).val
  match s with
  | .atom i _ => .atom i b
  | _ => .cap b

theorem summary_ok {s v} (h : Fits s v) : Fits (summary s) v := by
  have a := bounds h false false
  have b := h.pure
  cases s <;> simp only [summary, Fits, B.val]
  case atom => rw [Fits] at h; exact h
  all_goals exact ⟨b,a⟩


/-- Literal spines and bounded input arrays have the same interface. -/
def entries : S → Option (Nat × S)
  | .many n s => some (n.val,s)
  | .nil => some (0,.nil)
  | .cell none x xs => do
    let (n,t) ← entries xs
    return (n+1,if n = 0 then x else joinShape x t)
  | _ => none

theorem entries_ok {s v q} (h : Fits s v) (ok : entries s = some q) :
    ∃ xs, v = arr xs ∧ xs.length ≤ q.1 ∧ ∀ x ∈ xs, Fits q.2 x := by
  induction s generalizing v q <;> try cases ok
  case many => exact h
  case nil => exact ⟨[],h,Nat.le_refl _,by simp⟩
  case cell k x xs _ ih =>
    cases k <;> try cases ok
    rw [Fits] at h
    obtain ⟨a,t,rfl,ha,ht⟩ := h
    simp only [entries,bind,Option.bind_eq_some,Option.pure_def] at ok
    obtain ⟨⟨n,z⟩,hz,eq⟩ := ok
    cases eq
    obtain ⟨ys,rfl,len,els⟩ := ih ht hz
    refine ⟨a::ys,rfl,Nat.succ_le_succ len,?_⟩
    dsimp only
    intro y hy
    cases hy with
    | head => split; exact ha; exact either_ok (.inl ha)
    | tail _ hm =>
      split
      · rename_i hn
        have l : ys.length ≤ n := len
        have : ys = [] := List.length_eq_zero_iff.mp (by omega)
        subst ys; cases hm
      · exact either_ok (.inr (els _ hm))

def args (a t : S) : S := .cell none a (.cell none t .nil)

theorem args_ok {s t a x} (ha : Fits s a) (hx : Fits t x) :
    Fits (args s t) (arr [a,x]) := by
  simp only [args,Fits]
  exact ⟨_,_,rfl,ha,_,_,rfl,hx,rfl⟩

open Cost
/-- Re-evaluate the callback bound at each position. Count the list cell
    plus the call overhead, substitution and evaluation of the body. -/
def scan (model : Model) (p : P) (b : A) (item : S) : Nat → S → Option (S × Nat)
  | 0, a => some (a,1)
  | n+1, a => do
    let (.data t,w) ← bodyPrice model p b (.data (args a item)) | none
    guard ((width t).val < 2^256 && w.val < 2^256)
    let rest ← scan model p b item n (summary t)
    return (summary (joinShape a rest.1), 2 + (w.val + rest.2))

def budget (model : Model) (p : P) (b : A) (input : S) : Option Estimate := do
  let pair ← pairArgs input
  let shape ← entries pair.2
  guard (shape.1 ≤ 4096)
  let z ← scan model p b shape.2 shape.1 pair.1
  return (.data z.1,.num z.2)

inductive Chain (p : P) (e : E) : E → List E → E → Prop where
  | nil : Chain p e a [] a
  | cons : bindArgs p (arr [a,x]) = some bs →
      Run .eval (replace (dict bs) e) y → Chain p e y xs v → Chain p e a (x::xs) v

theorem pure_run {x} (h : pureJSON x = true) : Run .eval x x := by
  induction x <;> try cases h
  case lit => exact .literal
  case nil => exact .nil
  case obj i => exact .object (i h)
  case cell i j =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact .cell (i a) (j b)

/-- A left-associated application evaluates its accumulator before the
    following item. The lemma applies even when the initial term is code. -/
theorem chain_iff {p e a xs v} (items : ∀ x ∈ xs, pureJSON x = true) :
    Run .eval (foldExpr (.lam p e) a xs) v ↔
    ∃ u, Run .eval a u ∧ Chain p e u xs v := by
  induction xs generalizing a with
  | nil =>
    constructor
    · exact fun r => ⟨_,r,.nil⟩
    · rintro ⟨_,r,c⟩; cases c; exact r
  | cons x xs ih =>
    have h := items x (.head _)
    rw [foldExpr,ih (fun _ m => items _ (.tail _ m))]
    constructor
    · rintro ⟨y,r,c⟩
      generalize ea : arr [a,x] = input at r
      cases r with
      | lazy _ rf _ => cases rf
      | strict rf ra rc =>
        subst input
        cases rf
        cases ra with | cell ha rt =>
        cases rt with | cell hx rn =>
        cases rn
        cases data_id h hx
        generalize eq : E.lam p e = g at rc
        generalize arg : E.cell none _ _ = input at rc
        cases rc <;> try contradiction
        case beta m rb => cases eq; cases arg; exact ⟨_,ha,.cons m rb c⟩
    · rintro ⟨u,r,c⟩
      cases c with
      | cons m rb tail =>
        exact ⟨_,.strict .lambda (.cell r (.cell (pure_run h) .nil)) (.beta m rb),tail⟩

end Fold
end Wire
