import Lookup
import Primitives
namespace Wire
open Bridge Native

/-- Each successful analysis of a term describes every successful native run. -/
def Sound (go : A → Option A) : Prop := ∀ {a b e v},
    Rep a e → go a = some b → Run .eval e v → Rep b v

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

def beta (go : A → Option A) (p : P) (b arg : A) : Option A :=
  match p with
  | .lo x | .hi x => go (sub x arg b)
  | _ => none

theorem beta_ok {go p b arg x e v z bs} (ih : Sound go) (hb : Rep b e) (ha : Rep arg x)
    (ok : beta go p b arg = some z) (bind : bindArgs p x = some bs)
    (r : Run .eval (replace (dict bs) e) v) : Rep z v := by
  cases p <;> try cases ok
  all_goals
    rw [bindArgs] at bind
    split at bind <;> try contradiction
    cases bind
    exact ih (subst_ok hb ha _) ok r

def fallback (go : A → Option A) (fs : S) (p : P) (b : A) (a : S) : Option A :=
  match beta go p b (.data a) with
  | some (.data t) => some (.data (joinShape (hitShape fs) t))
  | _ => none

theorem fallback_ok {go fs p b a g x v z} (ih : Sound go)
    (hf : Rep (.cell none (.data (.obj fs)) (.lam p b)) g) (ha : Rep (.data a) x)
    (ok : fallback go fs p b a = some z) (r : Run .call (.ap g x) v) : Rep z v := by
  unfold fallback at ok
  split at ok <;> try contradiction
  rename_i t e
  cases ok
  cases hf with | cell h₁ h₂ =>
  have h := h₁.info
  rw [Fits] at h
  obtain ⟨u,rfl,hu⟩ := h
  cases h₂ with | lam hb =>
  rename_i body
  generalize eq : E.cell none (.obj u) (.lam p body) = callee at r
  cases r <;> try contradiction
  case lookup hl =>
    unfold table at eq
    split at eq <;> try contradiction
    cases eq
    exact .data (either_ok (.inl (hit_ok hu (find_mem hl))))
  case fallback _ harg run =>
    cases eq
    exact .data (either_ok (.inr (beta_ok ih hb ha e harg run).info))

def invoke (go : A → Option A) (f a : A) : Option A :=
  match f,a with
  | .lam p b, _ => beta go p b a
  | .data s, .data x => A.data <$> project s x
  | .prim op, .data x => A.data <$> primitive op x
  | .cell none (.data (.obj fs)) (.lam p b), .data x => fallback go fs p b x
  | _,_ => none

theorem no_builtin {go f a b op} (h : invoke go f a = some b)
    (r : Rep f (.fn op)) (mem : op ∈ ["If","And","Or"]) : False := by
  cases r <;> try cases h
  case data h => cases h.pure
  case prim =>
    cases a <;> try cases h
    simp at mem; rcases mem with rfl|rfl|rfl <;> cases h

theorem invoke_ok {go f a b g x v} (ih : Sound go) (hf : Rep f g) (ha : Rep a x)
    (ok : invoke go f a = some b) (r : Run .call (.ap g x) v) : Rep b v := by
  unfold invoke at ok
  split at ok <;> try contradiction
  · cases hf with | lam h =>
      rename_i body'
      generalize eq : E.lam _ body' = callee at r
      cases r <;> try contradiction
      case lookup =>
        unfold table at eq
        split at eq <;> contradiction
      case beta arg run =>
        cases eq
        exact beta_ok ih h ha ok arg run
  · rw [Option.map_eq_some] at ok
    obtain ⟨_,e,rfl⟩ := ok
    exact .data (project_ok hf.info ha.info e r)
  · rw [Option.map_eq_some] at ok
    obtain ⟨_,e,rfl⟩ := ok
    cases hf
    exact .data (prim_call ha.info e r)
  · exact fallback_ok ih hf ha ok r

theorem app_ok {go f a b g x v} (ih : Sound go) (hf : Rep f g) (ha : Rep a x)
    (ok : (go f).bind (fun fn => (go a).bind (invoke go fn)) = some b)
    (r : Run .eval (.ap g x) v) : Rep b v := by
  simp only [Option.bind_eq_some] at ok
  obtain ⟨_,h₁,_,h₂,h₃⟩ := ok
  cases r with
  | strict rf ra rc => exact invoke_ok ih (ih hf h₁ rf) (ih ha h₂ ra) h₃ rc
  | lazy mem rf _ => exact (no_builtin h₃ (ih hf h₁ rf) mem).elim

theorem array_map {f : E} {s t : S} (xs ys : List E)
    (els : ∀ x ∈ xs, Fits s x)
    (one : ∀ {x y}, Fits s x → Run .eval (.ap f x) y → Fits t y)
    (r : Run .eval (arr (xs.map (E.ap f))) (arr ys)) :
    ys.length = xs.length ∧ ∀ y ∈ ys, Fits t y := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases r; simp
  | cons x xs ih =>
    cases ys with
    | nil => cases r
    | cons y ys =>
      cases r with
      | cell hx ht =>
        obtain ⟨he,hs⟩ := ih ys (fun _ m => els _ (.tail _ m)) ht
        simp only [List.length_cons,he,true_and,List.forall_mem_cons]
        exact ⟨one (els x (.head _)) hx,hs⟩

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

theorem applied_map {f g : E} (r : Run .eval (.ap (.fn "Map") f) g) :
    ∃ u, g = .ap (.fn "Map") u ∧ Run .eval f u := by
  cases r with
  | lazy hop rf _ => cases rf; simp at hop
  | strict rf ra rc =>
    cases rf
    generalize eq : E.fn "Map" = callee at rc
    cases rc <;> try contradiction
    case lookup => unfold table at eq; split at eq <;> contradiction
    case partialMap => exact ⟨_,rfl,ra⟩
    case scalar h _ => cases eq; cases h
    case short h _ _ | both h _ _ _ => cases eq; simp at h
    all_goals simp at eq

theorem map_ok {go f a g x v fn n s t} (ih : Sound go)
    (hf : Rep f g) (ha : Rep a x)
    (h₁ : go f = some fn) (h₂ : go a = some (.data (.many n s)))
    (h₃ : go (.ap fn (.data s)) = some (.data t))
    (r : Run .eval (.ap (.ap (.fn "Map") g) x) v) : Fits (.many n t) v := by
  cases r with
  | lazy _ rf _ => obtain ⟨_,eq,_⟩ := applied_map rf; contradiction
  | strict rf ra rc =>
    obtain ⟨u,rfl,ru⟩ := applied_map rf
    have fnrep := ih hf h₁ ru
    have elem : ∀ {x y}, Fits s x → Run .eval (.ap u x) y → Fits t y := by
      intro x y hx ry
      cases ih (.ap fnrep (.data hx)) h₃ ry with | data ht => exact ht
    cases ih ha h₂ ra with | data ht =>
    rw [Fits] at ht
    obtain ⟨inputs,eq,cap,all⟩ := ht
    generalize eqf : E.ap (.fn "Map") u = callee at rc
    cases rc <;> try contradiction
    case lookup => unfold table at eqf; split at eqf <;> contradiction
    case map rm =>
      cases eqf
      cases arr_inj eq
      obtain ⟨len,each⟩ := array_map _ _ all elem rm
      rw [Fits]
      exact ⟨_,rfl,len ▸ cap,each⟩

theorem if_call {c x y v}
    (r : Run .call (.ap (.fn "If") (arr [c,x,y])) v) :
    Run .eval x v ∨ Run .eval y v := by
  generalize eq : E.fn "If" = callee at r
  generalize args : arr [c,x,y] = a at r
  cases r <;> try contradiction
  case scalar h _ => cases eq; cases h
  case branchT _ h => cases arr_inj args; exact .inl h
  case branchF _ h => cases arr_inj args; exact .inr h
  case short h _ _ | both h _ _ _ => cases eq; simp at h
  all_goals simp at eq

theorem if_result {c x y v}
    (r : Run .eval (.ap (.fn "If") (arr [c,x,y])) v)
    (X Y : E → Prop)
    (hx : ∀ {w}, Run .eval x w → X w) (hy : ∀ {w}, Run .eval y w → Y w)
    (px : ∀ {w}, X w → pureJSON w = true) (py : ∀ {w}, Y w → pureJSON w = true) :
    X v ∨ Y v := by
  generalize eq : arr [c,x,y] = args at r
  cases r with
  | lazy _ rf rc =>
    cases rf
    cases arr_inj eq
    exact (if_call rc).imp (fun h => hx h) (fun h => hy h)
  | strict rf ra rc =>
    cases rf
    subst args
    cases ra with | cell _ tail =>
      cases tail with | cell rx tail =>
        cases tail with | cell ry tail =>
          cases tail
          cases if_call rc with
          | inl h => rw [data_id (px (hx rx)) h]; exact .inl (hx rx)
          | inr h => rw [data_id (py (hy ry)) h]; exact .inr (hy ry)
end Wire
