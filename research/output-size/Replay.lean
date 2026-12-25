import WorkPlan

namespace Wire.Cost
open Bridge Native

/-- Completeness for successful native executions. This direction matters
    because a meter that simply reported an early error could otherwise
    satisfy a work bound while failing to deliver native results. -/
def Replay (model : Model) (go : Runner) := ∀ {a e z v},
    Rep a e → model a = some z → Run .eval e v → Hit (go e) v ∧ Rep z.1 v

theorem paid {n r x} (h : Hit r x) : Hit (pay n r) x := h

theorem continue_hit {r f x v} (p : Hit r x) (q : Hit (f x) v) :
    Hit (next r f) v := by unfold next; rw [show r.result = _ from p]; exact q

theorem read_fields (xs : Fields) : asFields (fields xs) = some ⟨xs,rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k,x⟩
    change asFields (.cell (some k) x (fields xs)) = _
    simp only [asFields,ih]; rfl

theorem read_table (xs : Fields) (fb : Fallback) :
    asTable (table xs fb) = some ⟨(xs,fb),rfl⟩ := by
  cases fb with
  | none => simp only [table,asTable,read_fields]; rfl
  | some p => cases p; simp only [table,asTable,read_fields]; rfl

theorem read_array (xs : List E) : asArray (arr xs) = some ⟨xs,rfl⟩ := by
  suffices ∀ (ys acc : List E) (p : ∀ z, arr ys = arr z → arr xs = arr (acc.reverse ++ z)),
      arrayLoop (arr xs) (arr ys) acc p = some ⟨xs,rfl⟩ from this xs [] (fun _ h => h)
  intro ys
  induction ys with
  | nil =>
    intro acc p
    have eq := arr_inj (p [] rfl)
    simp only [List.append_nil] at eq
    simp [arr,arrayLoop,eq.symm]
  | cons x ys ih => intro acc p; exact ih (x::acc) _

theorem replay_body {model go p b a e x z bs v} (r : Replay model go)
    (hb : Rep b e) (ha : Rep a x) (ok : bodyPrice model p b a = some z)
    (binds : bindArgs p x = some bs) (h : Run .eval (replace (dict bs) e) v) :
    Hit (bindBody go p e x) v := by
  rw [bindBody,binds]; apply paid
  cases p <;> try cases ok
  all_goals
    simp only [bodyPrice,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,rfl,_,_,_,_,_,hv,rfl⟩ := ok
    rw [bindArgs] at binds
    split at binds <;> try contradiction
    cases binds
    exact (r (subst_ok hb ha _) hv h).1

theorem replay_lookup {go xs fb key v} (h : findLast key xs = some v) :
    Hit (lookup go (fields xs) fb (.lit "str" key)) v := by
  simp only [lookup,read_fields,keyLookup,h]; rfl

theorem replay_merge {xs ys f g} :
    Hit (prim "Merge" (arr [table xs f,table ys g]))
      (deepMerge (depth (fields ys)) xs ys f g) := by
  unfold prim; apply paid
  simp only [show "Merge" ∉ ["If","And","Or","Map"] by decide,if_false,arr,List.foldr_cons,List.foldr_nil,Native.primitive,Native.combine,read_table]; rfl

theorem replay_scalar {op x k v} (ne : op ∉ ["If","And","Or","Map"])
    (tag : tags op = .prim) (p : scalarEval op x = .ok (k,v)) :
    Hit (prim op x) (.lit k v) := by
  have neq : op ≠ "Merge" := by intro e; subst op; cases tag
  simp at ne
  obtain ⟨a,b,c,d⟩ := ne
  unfold prim; split
  · simp [a,b,c,d] at *
  apply paid
  simp [Native.primitive,a,b,c,d,neq,tag,p,Hit,give]
  split <;> rename_i eq <;> split at eq <;> try contradiction
  all_goals rename_i ev; rw [p] at ev; cases ev <;> cases eq <;> rfl

theorem replay_prim {go s z op x v} (ok : primitive op s = some z)
    (r : Run .call (.ap (.fn op) x) v) : Hit (dispatch go (.fn op) x) v := by
  have ne : op ∉ ["If","And","Or","Map"] := by
    intro bad; simp [primitive,bad] at ok
  rw [show dispatch go (.fn op) x = prim op x by
    have : op ≠ "Map" := by intro e; subst op; cases ok
    simp [dispatch,this]]
  generalize e : E.fn op = g at r
  cases r <;> try contradiction
  case lookup => unfold table at e; split at e <;> contradiction
  case scalar tag r => cases e; exact replay_scalar ne tag r
  case merge => cases e; exact replay_merge
  case short h _ _ | both h _ _ _ =>
    cases e; simp at h; rcases h with rfl|rfl <;> cases ok
  all_goals cases e; cases ok

theorem replay_call {model go f a z g x v} (ih : Replay model go)
    (hf : Rep f g) (ha : Rep a x) (ok : price model f a = some z)
    (r : Run .call (.ap g x) v) : Hit (dispatch go g x) v := by
  unfold price at ok
  split at ok <;> try contradiction
  · cases hf with | lam h =>
      rename_i body
      generalize eq : E.lam _ body = callee at r
      cases r <;> try contradiction
      case lookup => unfold table at eq; split at eq <;> contradiction
      case beta arg run =>
        cases eq; exact replay_body ih h ha ok arg run
  · have hp := hf.info.pure
    cases r <;> try cases hp
    case fallback => simp [table,pureJSON] at hp
    case lookup fb hl =>
      cases fb
      · exact replay_lookup hl
      · simp [table,pureJSON] at hp
  · rw [Option.map_eq_some] at ok
    obtain ⟨_,e,_⟩ := ok
    cases hf; exact replay_prim e r
  · split at ok <;> try contradiction
    rename_i u w hbody
    cases hf with | cell left right =>
    have h := left.info
    rw [Fits] at h
    obtain ⟨fs,rfl,hs⟩ := h
    cases right with | lam hb =>
    rename_i body
    generalize eq : E.cell none (.obj fs) (.lam _ body) = callee at r
    cases r <;> try contradiction
    case lookup hl =>
      unfold table at eq; split at eq <;> try contradiction
      cases eq; exact replay_lookup hl
    case fallback miss arg run =>
      cases eq
      simp only [table,dispatch,lookup,read_fields,miss]
      exact paid (replay_body ih hb ha hbody arg run)
end Wire.Cost
