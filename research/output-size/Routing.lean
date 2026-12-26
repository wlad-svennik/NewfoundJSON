import FoldLogic
namespace Wire
open Bridge Native

/-- Each successful analysis of a term describes every successful native run. -/
def Sound (go : A → Option A) : Prop := ∀ {a b e v},
    Rep a e → go a = some b → Run .eval e v → Rep b v

def beta (go : A → Option A) (p : P) (b arg : A) : Option A :=
  (instantiate p b arg).bind go

theorem beta_ok {go p b arg x e v z bs} (ih : Sound go) (hb : Rep b e) (ha : Rep arg x)
    (ok : beta go p b arg = some z) (bind : bindArgs p x = some bs)
    (r : Run .eval (replace (dict bs) e) v) : Rep z v := by
  obtain ⟨_,hi,hz⟩ := Option.bind_eq_some.mp ok
  exact ih (instantiate_ok hb ha hi bind) hz r

def zeroCost (go : A → Option A) : Cost.Model := fun a => (fun v => (v,.num 0)) <$> go a

theorem zeroCost_ok {go} (ih : Sound go) : Fold.Reflects (zeroCost go) := by
  intro a e z v h ok r
  obtain ⟨_,hv,rfl⟩ := Option.map_eq_some.mp ok
  exact ih h hv r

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
  | .prim "Fold",.lam p b => some (.ap (.prim "Fold") (.lam p b))
  | .ap (.prim "Fold") (.lam p b),.data x => Prod.fst <$> Fold.budget (zeroCost go) p b x
  | _,_ => none

theorem no_builtin {go f a b op} (h : invoke go f a = some b)
    (r : Rep f (.fn op)) (mem : op ∈ ["If","And","Or"]) : False := by
  cases r <;> try cases h
  case data h => cases h.pure
  case prim =>
    simp at mem; rcases mem with rfl|rfl|rfl <;> cases a <;> cases h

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
  · cases hf; cases ok
    rw [Fold.partial_result r]
    exact .ap .prim ha
  · obtain ⟨_,h,rfl⟩ := Option.map_eq_some.mp ok
    cases hf with | ap left right =>
    cases left
    cases right with | lam body =>
    exact Fold.budget_result (zeroCost_ok ih) ha.info body h r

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
    case fold | filter => simp at eqf
    case map rm =>
      cases eqf
      cases arr_inj eq
      obtain ⟨len,each⟩ := array_map _ _ all elem rm
      rw [Fits]
      exact ⟨_,rfl,len ▸ cap,each⟩

theorem partial_filter {f g : E} (r : Run .eval (.ap (.fn "Filter") f) g) :
    ∃ u, g = .ap (.fn "Filter") u ∧ Run .eval f u ∧ callable u = true := by
  cases r with
  | lazy hop rf _ => cases rf; simp at hop
  | strict rf ra rc =>
    cases rf
    generalize eq : E.fn "Filter" = callee at rc
    cases rc <;> try contradiction
    case lookup => unfold table at eq; split at eq <;> contradiction
    case partialFilter h => exact ⟨_,rfl,ra,h⟩
    case scalar h _ => cases eq; cases h
    case short h _ _ | both h _ _ _ => cases eq; simp at h
    all_goals simp at eq

theorem filtered_run {g x v} (r : Run .eval (.ap (.ap (.fn "Filter") g) x) v) :
    ∃ u xs bs ys, Run .eval g u ∧ callable u = true ∧ Run .eval x (arr xs) ∧
      Run .eval (arr (xs.map (E.ap u))) (arr bs) ∧ Select xs bs ys ∧ v = arr ys := by
  cases r with
  | lazy _ rf _ => obtain ⟨_,eq,_⟩ := partial_filter rf; contradiction
  | strict rf ra rc =>
    obtain ⟨u,rfl,ru,h⟩ := partial_filter rf
    generalize eq : E.ap (.fn "Filter") u = callee at rc
    cases rc <;> try contradiction
    case lookup => unfold table at eq; split at eq <;> contradiction
    case fold | map => simp at eq
    case filter rm s =>
      cases eq
      exact ⟨_,_,_,_,ru,h,ra,rm,s,rfl⟩

theorem fits_sublist {xs ys : List E} {n s} (h : Fits (.many n s) (arr xs))
    (sub : ys.Sublist xs) : Fits (.many n s) (arr ys) := by
  rw [Fits] at h ⊢
  obtain ⟨_,e,b,m⟩ := h
  cases arr_inj e
  exact ⟨_,rfl,Nat.le_trans sub.length_le b,fun y hy => m y (sub.subset hy)⟩

theorem no_scalar_logic {isOr : Bool} {a kv} :
    scalarEval (logicName isOr) a ≠ .ok kv := by
  cases isOr <;> simp only [logicName] <;> intro ok <;>
    unfold scalarEval at ok <;> (split at ok <;> try contradiction)
  all_goals
    rename_i x y _ _ _
    unfold Num.calculate at ok
    simp only [Bool.not_false,ite_true,ite_false,reduceCtorEq] at ok
    split at ok <;> try contradiction
    cases hx : Num.number x <;> cases hy : Num.number y <;>
      simp [hx,hy,Num.cmp,bind,Except.bind,pure,Except.pure] at ok

theorem logic_call {isOr : Bool} {x y v}
    (r : Run .call (.ap (.fn (logicName isOr)) (arr [x,y])) v) :
    ∃ b, v = boolLit b := by
  generalize eq : E.fn (logicName isOr) = callee at r
  generalize args : arr [x,y] = a at r
  cases r <;> try contradiction
  case scalar _ h => cases eq; exact (no_scalar_logic h).elim
  case short => exact ⟨_,rfl⟩
  case both => exact ⟨_,rfl⟩
  all_goals cases isOr <;> simp [logicName] at eq

theorem logic_result {isOr : Bool} {x y v}
    (r : Run .eval (.ap (.fn (logicName isOr)) (arr [x,y])) v) :
    Fits (.atom false (.num 5)) v := by
  generalize eq : arr [x,y] = args at r
  cases r with
  | lazy _ rf rc =>
    cases rf
    obtain ⟨b,rfl⟩ := logic_call (eq ▸ rc)
    cases b
    · exact truth_ok false
    · exact truth_ok true
  | strict rf ra rc =>
    cases rf
    subst args
    cases ra with | cell _ tail =>
      cases tail with | cell _ tail =>
        cases tail
        obtain ⟨b,rfl⟩ := logic_call rc
        cases b
        · exact truth_ok false
        · exact truth_ok true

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
