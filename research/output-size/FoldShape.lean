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

theorem cell_fits_cap {c a r} (h : Fits (.cap c) (.cell none a r)) :
    Fits (.cap c) a ∧ Fits (.cap c) r := by
  rw [Fits] at h
  obtain ⟨hp, hm⟩ := h
  obtain ⟨pa, pr⟩ := Bool.and_eq_true_iff.mp hp
  have mr : measure r false false ≤ measure (.cell none a r) false false := by
    cases r <;> simp [measure, opening, keyCost, lastCost] <;> first | omega | (split <;> omega)
  have ma : measure a false false ≤ measure (.cell none a r) false false := by
    simp [measure, opening, keyCost]; split <;> omega
  exact ⟨⟨pa, Nat.le_trans ma hm⟩, ⟨pr, Nat.le_trans mr hm⟩⟩

theorem cell_fits_many {n s a r} (h : Fits (.many n s) (.cell none a r)) :
    Fits s a ∧ Fits (.many n s) r := by
  rw [Fits] at h
  obtain ⟨xs, eq, len, els⟩ := h
  cases xs with
  | nil => cases eq
  | cons x ys =>
    injection eq with _ hx hr
    subst hx hr
    exact ⟨els _ (.head _), ys, rfl, Nat.le_of_succ_le len, fun y m => els _ (.tail _ m)⟩

-- A loop with several writes passes [[a,b,...],item] to its step.
-- Substitute data components sequentially, keeping a single copy of
-- the body. No commutation of substitutions on arbitrary closures.
def unpackData : P → S → A → Option A
  | .lo x,s,b | .hi x,s,b => some (sub x (.data s) b)
  | .nil,.nil,b | .nil,.cap _,b | .nil,.many _ _,b => some b
  | .cons p q,.cell none s t,b => (unpackData p s b).bind (unpackData q t)
  | .cons p q,.cap c,b => (unpackData p (.cap c) b).bind (unpackData q (.cap c))
  | .cons p q,.many n s,b => (unpackData p s b).bind (unpackData q (.many n s))
  | _,_,_ => none

theorem unpack_ok {p s b e v bs z} (hb : Rep b e) (ha : Fits s v)
    (ok : unpackData p s b = some z) (m : bindArgs p v = some bs) :
    Rep z (replace (dict bs) e) ∧ (∀ x y, dict bs x = some y → pureJSON y = true) := by
  induction p generalizing s b e v bs z with
  | lo x | hi x =>
    rw [bindArgs] at m
    split at m <;> try contradiction
    cases m
    rw [unpackData] at ok
    cases ok
    refine ⟨subst_ok hb (.data ha) _,?_⟩
    intro k y h
    simp [dict] at h
    exact h.2 ▸ ha.pure
  | nil =>
    cases v <;> cases m
    cases s <;> try cases ok
    all_goals
      rw [show dict [] = fun _ => none from rfl,replace_none]
      exact ⟨hb,by intros; contradiction⟩
  | cons p q ih jh =>
    cases v <;> try cases m
    case cell vk a r =>
      cases vk <;> try cases m
      simp only [bindArgs,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at m
      obtain ⟨xs,mx,ys,my,rfl⟩ := m
      have combine : ∀ {s1 s2 u}, Fits s1 a → Fits s2 r →
          unpackData p s1 b = some u → unpackData q s2 u = some z →
          Rep z (replace (dict (xs ++ ys)) e) ∧
          (∀ x y, dict (xs ++ ys) x = some y → pureJSON y = true) := by
        intro s1 s2 u l h hu hz
        obtain ⟨rep,px⟩ := ih hb l hu mx
        obtain ⟨fin,py⟩ := jh rep h hz my
        rw [replace_data_pair _ _ _ px] at fin
        rw [show dict (xs ++ ys) = fun n => (dict xs n).or (dict ys n) from funext (dict_append xs ys)]
        refine ⟨fin,?_⟩
        intro k y eq
        dsimp only at eq
        cases z : dict xs k with
        | none => rw [z] at eq; exact py k y eq
        | some a => rw [z] at eq; cases eq; exact px k _ z
      cases s <;> try cases ok
      case cap c =>
        rw [unpackData,Option.bind_eq_some] at ok
        obtain ⟨u,hu,hz⟩ := ok
        obtain ⟨l,h⟩ := cell_fits_cap ha
        exact combine l h hu hz
      case cell k s t =>
        cases k <;> try cases ok
        rw [Fits] at ha
        obtain ⟨_,_,eq,l,h⟩ := ha
        injection eq with _ ha1 hr1
        subst ha1 hr1
        rw [unpackData,Option.bind_eq_some] at ok
        obtain ⟨u,hu,hz⟩ := ok
        exact combine l h hu hz
      case many n s =>
        rw [unpackData,Option.bind_eq_some] at ok
        obtain ⟨u,hu,hz⟩ := ok
        obtain ⟨l,h⟩ := cell_fits_many ha
        exact combine l h hu hz

def instantiate (p : P) (b arg : A) : Option A :=
  match arg with
  | .data s => unpackData p s b
  | _ => match p with
    | .lo x | .hi x => some (sub x arg b)
    | _ => none

theorem instantiate_ok {b e arg v p bs z} (hb : Rep b e) (ha : Rep arg v)
    (ok : instantiate p b arg = some z) (m : bindArgs p v = some bs) :
    Rep z (replace (dict bs) e) := by
  unfold instantiate at ok
  split at ok
  · exact (unpack_ok hb ha.info ok m).1
  · split at ok <;> try contradiction
    all_goals
      cases ok; rw [bindArgs] at m; split at m <;> try contradiction
      cases m; exact subst_ok hb ha _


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
def slot (s : S) : S :=
  let b := B.num (width s).val
  match s with
  | .atom i _ => .atom i b
  | _ => .cap b

theorem slot_ok {s v} (h : Fits s v) : Fits (slot s) v := by
  have a := bounds h false false
  have b := h.pure
  cases s <;> simp only [slot, Fits, B.val]
  case atom => rw [Fits] at h; exact h
  all_goals exact ⟨b,a⟩


/-- Keep a fixed outer tuple. Collapse each component separately, so
    iterating [a,a] never doubles the symbolic tree from the previous step. -/
def summary : S → S
  | .nil => .nil
  | .cell none a t => .cell none (slot a) (summary t)
  | s => slot s

theorem summary_ok {s v} (h : Fits s v) : Fits (summary s) v := by
  induction s generalizing v <;> try exact slot_ok h
  case nil => exact h
  case cell k a t _ ih =>
    cases k with
    | some => exact slot_ok h
    | none =>
      rw [Fits] at h
      obtain ⟨x,y,rfl,u,v⟩ := h
      exact ⟨_,_,rfl,slot_ok u,ih v⟩

def joinState : S → S → S
  | .nil,.nil => .nil
  | .cell none x xs,.cell none y ys => .cell none (joinShape x y) (joinState xs ys)
  | s,t => joinShape s t

theorem join_ok {s t v} (h : Fits s v ∨ Fits t v) : Fits (joinState s t) v := by
  induction s generalizing t v <;> try exact either_ok h
  case nil =>
    cases t <;> try exact either_ok h
    exact h.elim id id
  case cell k a b _ ih =>
    cases k <;> try exact either_ok h
    cases t <;> try exact either_ok h
    case cell l x y =>
      cases l <;> try exact either_ok h
      rw [Fits,Fits] at h
      rcases h with ⟨u,w,rfl,hu,hw⟩|⟨u,w,rfl,hu,hw⟩
      · exact ⟨_,_,rfl,either_ok (.inl hu),ih (.inl hw)⟩
      · exact ⟨_,_,rfl,either_ok (.inr hu),ih (.inr hw)⟩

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
    return (summary (joinState a rest.1), 2 + (w.val + rest.2))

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
