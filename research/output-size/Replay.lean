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

theorem replay_body {model go p b a e x z bs v} (r : Replay model go)
    (hb : Rep b e) (ha : Rep a x) (ok : bodyPrice model p b a = some z)
    (binds : bindArgs p x = some bs) (h : Run .eval (replace (dict bs) e) v) :
    Hit (bindBody go p e x) v := by
  rw [bindBody,binds]; apply paid
  simp only [bodyPrice,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,i,_,_,_,_,_,hv,rfl⟩ := ok
  exact (r (instantiate_ok hb ha i binds) hv h).1

theorem replay_scan {m go p b item n s z e a xs v} (ih : Replay m go) (hb : Rep b e)
    (ok : Fold.scan m p b item n s = some z) (ha : Fits s a)
    (len : xs.length ≤ n) (els : ∀ x ∈ xs, Fits item x)
    (c : Fold.Chain p e a xs v) : Hit (reduceItems go p e a xs) v := by
  induction n generalizing s z a xs with
  | zero =>
    cases xs <;> try solve | simp at len
    cases c; rfl
  | succ n it =>
    obtain ⟨t,w,rest,price,tail,rfl⟩ := Fold.scan_step ok
    cases c with
    | nil => rfl
    | cons m r c =>
      have arg := Rep.data (Fold.args_ok ha (els _ (.head _)))
      have here := replay_body ih hb arg price m r
      have sound : Fold.Reflects _ := fun h ok ev => (ih h ok ev).2
      have hy := Fold.body_result sound hb arg price m r
      rw [reduceItems]; apply paid
      exact continue_hit here (it tail (Fold.summary_ok hy.info)
        (Nat.le_of_succ_le_succ len) (fun _ h => els _ (.tail _ h)) c)

theorem replay_fold {m go p b input z x e v} (ih : Replay m go)
    (hb : Rep b e) (h : Fits input x) (ok : Fold.budget m p b input = some z)
    (r : Run .call (.ap (.ap (.fn "Fold") (.lam p e)) x) v) :
    Hit (folded go p e x) v := by
  obtain ⟨s,item,n,t,w,a,xs,rfl,ha,len,els,chk,rfl⟩ := Fold.budget_spec h ok
  simp only [folded,h.pure,if_true,read_fold]
  exact replay_scan ih hb chk ha len els (Fold.result ha.pure (fun _ m => (els _ m).pure) r)

theorem replay_lookup {go xs fb key v} (h : findLast key xs = some v) :
    Hit (lookup go (fields xs) fb (.lit "str" key)) v := by
  simp only [lookup,read_fields,keyLookup,h]; rfl

theorem replay_merge {xs ys f g} :
    Hit (prim "Merge" (arr [table xs f,table ys g]))
      (deepMerge (depth (fields ys)) xs ys f g) := by
  unfold prim; apply paid
  simp only [show "Merge" ∉ controlOps by decide,if_false,arr,List.foldr_cons,List.foldr_nil,Native.primitive,Native.combine,read_table]; rfl

theorem replay_keys {xs fb} : Hit (prim "Keys" (table xs fb)) (keyArray xs) := by
  unfold prim; apply paid
  simp [controlOps,Native.primitive,Native.dataPrimitive,Native.enumerateKeys,read_table,Hit,give]; rfl

theorem replay_join {a s} (h : joinStrings a = some s) :
    Hit (prim "Join" a) (.lit "str" s) := by
  unfold prim; apply paid
  simp [controlOps,Native.primitive,Native.dataPrimitive,Native.joinText,Hit,give]
  split <;> rename_i eq <;> split at eq <;> try contradiction
  all_goals rename_i ev; rw [h] at ev; cases ev <;> cases eq <;> rfl

theorem replay_scalar {op x k v} (ne : op ∉ controlOps)
    (tag : tags op = .prim) (p : scalarEval op x = .ok (k,v)) :
    Hit (prim op x) (.lit k v) := by
  have neq : op ≠ "Merge" := by intro e; subst op; cases tag
  simp [controlOps] at ne
  obtain ⟨a,b,c,d,f,g⟩ := ne
  have keys : op ≠ "Keys" := by intro e; subst op; cases tag
  have join : op ≠ "Join" := by intro e; subst op; exact no_scalar_join p
  unfold prim; split
  · simp [controlOps,a,b,c,d,f,g,keys,join] at *
  apply paid
  simp [Native.primitive,Native.dataPrimitive,a,b,c,d,f,g,keys,join,neq,tag,p,Hit,give]
  split <;> rename_i eq <;> split at eq <;> try contradiction
  all_goals rename_i ev; rw [p] at ev; cases ev <;> cases eq <;> rfl

theorem replay_prim {go s z op x v} (ok : primitive op s = some z)
    (r : Run .call (.ap (.fn op) x) v) : Hit (dispatch go (.fn op) x) v := by
  have ne : op ∉ controlOps := by
    intro bad; simp [primitive,bad] at ok
  rw [show dispatch go (.fn op) x = prim op x by
    have : op ≠ "Map" := by intro e; subst op; cases ok
    have nf : op ≠ "Fold" := by intro e; subst op; cases ok
    have ns : op ≠ "Filter" := by intro e; subst op; cases ok
    simp [dispatch,this,nf,ns]]
  generalize e : E.fn op = g at r
  cases r <;> try contradiction
  case lookup => unfold table at e; split at e <;> contradiction
  case scalar tag r => cases e; exact replay_scalar ne tag r
  case merge => cases e; exact replay_merge
  case keys => cases e; exact replay_keys
  case join h => cases e; exact replay_join h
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
  · cases hf; cases ha
    rw [Fold.partial_result r]; rfl
  · cases hf with | ap left right =>
    cases left
    cases right with | lam h =>
    exact replay_fold ih h ha.info ok r
end Wire.Cost
