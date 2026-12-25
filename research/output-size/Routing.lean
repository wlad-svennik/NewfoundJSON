import Symbolic
namespace Wire
open Bridge Native

/-- Each successful analysis of a term describes every successful native run. -/
def Sound (go : A → Option A) : Prop := ∀ {a b e v},
    Rep a e → go a = some b → Run .eval e v → Rep b v

def invoke (go : A → Option A) (f a : A) : Option A :=
  match f,a with
  | .lam (.lo x) b, _ | .lam (.hi x) b, _ => go (sub x a b)
  | .data (.obj fs), .data (.key k) => (field k none fs).map A.data
  | _,_ => none

theorem no_builtin {go f a b op} (h : invoke go f a = some b) (r : Rep f (.fn op)) : False := by
  cases r <;> try cases h
  case data h => cases h.pure

theorem invoke_ok {go f a b g x v} (ih : Sound go) (hf : Rep f g) (ha : Rep a x)
    (ok : invoke go f a = some b) (r : Run .call (.ap g x) v) : Rep b v := by
  cases f <;> try cases ok
  case lam p body =>
    cases hf with
    | lam h =>
      rename_i body'
      generalize eq : E.lam p body' = callee at r
      cases r <;> try contradiction
      case lookup =>
        unfold table at eq
        split at eq <;> contradiction
      case beta arg run =>
        cases eq
        cases p <;> try cases ok
        all_goals
          rw [bindArgs] at arg
          split at arg <;> try contradiction
          cases arg
          exact ih (subst_ok h ha _) ok run
  case data s =>
    cases s <;> try cases ok
    case obj fs =>
      cases a <;> try cases ok
      case data u =>
        cases u <;> try cases ok
        case key k =>
          have hx : Fits (.key k) x := by cases ha; assumption
          rw [Fits] at hx; subst x
          have ht : Fits (.obj fs) g := by cases hf; assumption
          rw [Fits] at ht
          obtain ⟨xs,rfl,hxs⟩ := ht
          change (A.data <$> field k none fs) = some b at ok
          rw [Option.map_eq_some] at ok
          obtain ⟨z,hz,rfl⟩ := ok
          generalize eq : E.obj xs = callee at r
          generalize ec : E.lit "str" k = arg at r
          cases r <;> try contradiction
          case lookup hl =>
            cases ec
            unfold table at eq
            split at eq <;> try contradiction
            cases eq
            exact .data ((field_ok hxs hz).2 _ hl)

theorem app_ok {go f a b g x v} (ih : Sound go) (hf : Rep f g) (ha : Rep a x)
    (ok : (go f).bind (fun fn => (go a).bind (invoke go fn)) = some b)
    (r : Run .eval (.ap g x) v) : Rep b v := by
  simp only [Option.bind_eq_some] at ok
  obtain ⟨_,h₁,_,h₂,h₃⟩ := ok
  cases r with
  | strict rf ra rc => exact invoke_ok ih (ih hf h₁ rf) (ih ha h₂ ra) h₃ rc
  | lazy _ rf _ => exact (no_builtin h₃ (ih hf h₁ rf)).elim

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

def joinShape (s t : S) := S.cap (.peak (width s) (width t))

theorem either_ok {s t v} (h : Fits s v ∨ Fits t v) : Fits (joinShape s t) v := by
  rw [joinShape,Fits,B.val]
  cases h with
  | inl p => exact ⟨p.pure,Nat.le_trans (bounds p false false) (Nat.le_max_left _ _)⟩
  | inr p => exact ⟨p.pure,Nat.le_trans (bounds p false false) (Nat.le_max_right _ _)⟩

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
