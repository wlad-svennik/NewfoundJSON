import Replay
namespace Wire.Cost
open Bridge Native

def Chosen (c x y v : E) : Prop :=
  (Run .eval c (boolLit true) ∧ Run .eval x v) ∨
  (Run .eval c (boolLit false) ∧ Run .eval y v)

theorem chosen {c x y v} (r : Run .call (.ap (.fn "If") (arr [c,x,y])) v) :
    Chosen c x y v := by
  generalize eq : E.fn "If" = callee at r
  generalize args : arr [c,x,y] = a at r
  cases r <;> try contradiction
  case scalar h _ => cases eq; cases h
  case branchT g h => cases arr_inj args; exact .inl ⟨g,h⟩
  case branchF g h => cases arr_inj args; exact .inr ⟨g,h⟩
  case short h _ _ | both h _ _ _ => cases eq; simp at h
  all_goals simp at eq

def ReplaysData (go : Runner) (e : E) :=
  ∀ {v}, Run .eval e v → Hit (go e) v ∧ pureJSON v = true

theorem branch_hit {go c x y v} (hc : ReplaysData go c)
    (hx : ReplaysData go x) (hy : ReplaysData go y)
    (r : Run .eval (.ap (.fn "If") (arr [c,x,y])) v) :
    Hit (tree go (.ap (.fn "If") (arr [c,x,y]))) v := by
  have choice : Chosen c x y v := by
    generalize eq : arr [c,x,y] = args at r
    cases r with
    | lazy _ rf rc => cases rf; cases arr_inj eq; exact chosen rc
    | strict rf ra rc =>
      cases rf
      subst args
      cases ra with | cell g tail =>
      cases tail with | cell a tail =>
      cases tail with | cell b tail =>
      cases tail
      rcases chosen rc with ⟨p,q⟩ | ⟨p,q⟩
      · have he := data_id (hc g).2 p; rw [← he] at g
        rw [data_id (hx a).2 q]
        exact .inl ⟨g,a⟩
      · have he := data_id (hc g).2 p; rw [← he] at g
        rw [data_id (hy b).2 q]
        exact .inr ⟨g,b⟩
  simp only [tree,next,give,pay,invoke,choose,arr,List.foldr_cons,List.foldr_nil]
  rcases choice with ⟨p,q⟩ | ⟨p,q⟩
  · rw [show (go c).result = _ from (hc p).1]; exact (hx q).1
  · rw [show (go c).result = _ from (hc p).1]; exact (hy q).1

def LogicChosen (isOr : Bool) (x y v : E) : Prop :=
  (Run .eval x (boolLit isOr) ∧ v = boolLit isOr) ∨
  (∃ b, Run .eval x (boolLit (!isOr)) ∧ Run .eval y (boolLit b) ∧ v = boolLit b)

theorem logic_chosen {isOr : Bool} {x y v}
    (r : Run .call (.ap (.fn (logicName isOr)) (arr [x,y])) v) :
    LogicChosen isOr x y v := by
  generalize eq : E.fn (logicName isOr) = callee at r
  generalize args : arr [x,y] = a at r
  cases r <;> try contradiction
  case scalar _ h => cases eq; exact (no_scalar_logic h).elim
  case short _ hfl g =>
    cases eq; cases arr_inj args; subst hfl
    cases isOr <;> exact .inl ⟨g,rfl⟩
  case both _ hfl g h =>
    cases eq; cases arr_inj args; subst hfl
    cases isOr <;> exact .inr ⟨_,g,h,rfl⟩
  all_goals cases isOr <;> simp [logicName] at eq

theorem logic_hit {go} {isOr : Bool} {x y v}
    (hx : ReplaysData go x) (hy : ReplaysData go y)
    (r : Run .eval (.ap (.fn (logicName isOr)) (arr [x,y])) v) :
    Hit (tree go (.ap (.fn (logicName isOr)) (arr [x,y]))) v := by
  have choice : LogicChosen isOr x y v := by
    generalize eq : arr [x,y] = args at r
    cases r with
    | lazy _ rf rc => cases rf; cases arr_inj eq; exact logic_chosen rc
    | strict rf ra rc =>
      cases rf
      subst args
      cases ra with | cell a tail =>
      cases tail with | cell b tail =>
      cases tail
      rcases logic_chosen rc with ⟨p,rfl⟩ | ⟨res,p,q,rfl⟩
      · rw [← data_id (hx a).2 p] at a
        exact .inl ⟨a,rfl⟩
      · rw [← data_id (hx a).2 p] at a
        rw [← data_id (hy b).2 q] at b
        exact .inr ⟨res,a,b,rfl⟩
  cases isOr <;>
    simp only [logicName,tree,next,give,pay,invoke,chooseLogic,arr,List.foldr_cons,List.foldr_nil,
      Bool.not_false,Bool.not_true,ite_true,ite_false]
  · rcases choice with ⟨p,rfl⟩ | ⟨res,p,q,rfl⟩
    · rw [show (go x).result = _ from (hx p).1]; rfl
    · rw [show (go x).result = _ from (hx p).1, show (go y).result = _ from (hy q).1]
      cases res <;> rfl
  · rcases choice with ⟨p,rfl⟩ | ⟨res,p,q,rfl⟩
    · rw [show (go x).result = _ from (hx p).1]; rfl
    · rw [show (go x).result = _ from (hx p).1, show (go y).result = _ from (hy q).1]
      cases res <;> rfl

theorem loop_complete {go f xs ys}
    (each : ∀ x ∈ xs, ∀ y, Run .eval (.ap f x) y → Hit (go (.ap f x)) y)
    (r : Run .eval (arr (xs.map (E.ap f))) (arr ys)) : Hit (loop go f xs) (arr ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases r; rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases r
    | cons y ys =>
      cases r with | cell h t =>
      rw [loop]
      apply paid
      apply continue_hit (each x (.head _) _ h)
      apply continue_hit (ih (fun _ m => each _ (.tail _ m)) t)
      rfl

theorem partial_run {f g : E} (r : Run .eval (.ap (.fn "Map") f) g) :
    ∃ u, g = .ap (.fn "Map") u ∧ Run .eval f u ∧ callable u = true := by
  cases r with
  | lazy _ rf _ => cases rf; simp at *
  | strict rf ra rc =>
    cases rf
    generalize eq : E.fn "Map" = callee at rc
    cases rc <;> try contradiction
    case lookup => unfold table at eq; split at eq <;> contradiction
    case partialMap h => exact ⟨_,rfl,ra,h⟩
    case scalar h _ => cases eq; cases h
    case short h _ _ | both h _ _ _ => cases eq; simp at h
    all_goals simp at eq

theorem map_hit {go f g x v n s}
    (hf : ∀ {u}, Run .eval g u → Hit (tree go g) u ∧ Rep f u)
    (ha : ∀ {z}, Run .eval x z → Hit (tree go x) z ∧ Fits (.many n s) z)
    (each : ∀ u y w, Rep f u → Fits s y → Run .eval (.ap u y) w → Hit (go (.ap u y)) w)
    (r : Run .eval (.ap (.ap (.fn "Map") g) x) v) :
    Hit (tree go (.ap (.ap (.fn "Map") g) x)) v := by
  cases r with
  | lazy _ rf _ => obtain ⟨_,eq,_⟩ := partial_run rf; contradiction
  | strict rf ra rc =>
    obtain ⟨u,rfl,ru,call⟩ := partial_run rf
    obtain ⟨a,p⟩ := hf ru
    obtain ⟨b,q⟩ := ha ra
    rw [Fits] at q
    obtain ⟨xs,rfl,_,els⟩ := q
    generalize eq : E.ap (.fn "Map") u = callee at rc
    generalize ea : arr xs = inputs at rc
    cases rc <;> try contradiction
    case lookup => unfold table at eq; split at eq <;> contradiction
    case fold | filter => simp at eq
    case map rm =>
      cases eq
      cases arr_inj ea
      simp only [tree,invoke,give,next,pay,dispatch,show (tree go g).result = _ from a,
        show (tree go x).result = _ from b,call,if_true,mapped,read_array]
      exact loop_complete (fun _ m _ h => each _ _ _ p (els _ m) h) rm

theorem filter_hit {go f g x v n s}
    (hf : ∀ {u}, Run .eval g u → Hit (tree go g) u ∧ Rep f u)
    (ha : ∀ {z}, Run .eval x z → Hit (tree go x) z ∧ Fits (.many n s) z)
    (each : ∀ u y w, Rep f u → Fits s y → Run .eval (.ap u y) w → Hit (go (.ap u y)) w)
    (r : Run .eval (.ap (.ap (.fn "Filter") g) x) v) :
    Hit (tree go (.ap (.ap (.fn "Filter") g) x)) v := by
  obtain ⟨u,xs,bs,ys,ru,call,ra,rm,sel,rfl⟩ := filtered_run r
  obtain ⟨a,p⟩ := hf ru
  obtain ⟨b,q⟩ := ha ra
  rw [Fits] at q
  obtain ⟨_,e,_,els⟩ := q
  cases arr_inj e
  simp only [tree,invoke,give,next,pay,dispatch,show (tree go g).result = _ from a,
    show (tree go x).result = _ from b,call,if_true,filtered,read_array]
  apply continue_hit (loop_complete (fun _ m _ h => each _ _ _ p (els _ m) h) rm)
  simp only [applyMask,read_array]
  simp only [sel.complete]
  rfl

end Wire.Cost
