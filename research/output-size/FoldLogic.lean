import FoldShape
namespace Wire.Fold
open Cost Bridge Native

def Reflects (m : Model) := ∀ {a e z v}, Rep a e → m a = some z →
  Run .eval e v → Rep z.1 v

theorem body_result {m p b a e x z bs v} (ih : Reflects m)
    (hb : Rep b e) (ha : Rep a x) (ok : bodyPrice m p b a = some z)
    (binds : bindArgs p x = some bs) (h : Run .eval (replace (dict bs) e) v) :
    Rep z.1 v := by
  simp only [bodyPrice,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,i,_,_,_,_,_,hv,rfl⟩ := ok
  have hr := ih (instantiate_ok hb ha i binds) hv h
  exact hr

theorem scan_step {m p b item n a z} (h : scan m p b item (n+1) a = some z) :
    ∃ t w rest, bodyPrice m p b (.data (args a item)) = some (.data t,w) ∧
      scan m p b item n (summary t) = some rest ∧
      z = (summary (joinState a rest.1), 2 + (w.val + rest.2)) := by
  simp only [scan,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at h
  obtain ⟨⟨u,w⟩,hq,h⟩ := h
  cases u <;> try contradiction
  simp only [Option.bind_eq_some,Option.some.injEq] at h
  obtain ⟨_,_,_,r,eq⟩ := h
  exact ⟨_,_,_,hq,r,eq.symm⟩

theorem scan_result {m p b item n s z e a xs v} (ih : Reflects m) (hb : Rep b e)
    (ok : scan m p b item n s = some z) (ha : Fits s a)
    (len : xs.length ≤ n) (els : ∀ x ∈ xs, Fits item x)
    (c : Chain p e a xs v) : Fits z.1 v := by
  induction n generalizing s z a xs with
  | zero =>
    cases xs <;> try solve | simp at len
    cases c; cases ok; exact ha
  | succ n ih' =>
    obtain ⟨t,w,rest,price,tail,rfl⟩ := scan_step ok
    apply summary_ok
    cases c with
    | nil => exact join_ok (.inl ha)
    | cons m r c =>
      have hy := body_result ih hb (.data (args_ok ha (els _ (.head _)))) price m r
      exact join_ok (.inr (ih' tail (summary_ok hy.info)
        (Nat.le_of_succ_le_succ len) (fun _ h => els _ (.tail _ h)) c))

theorem partial_result {x v} (r : Run .call (.ap (.fn "Fold") x) v) :
    v = .ap (.fn "Fold") x := by
  generalize ef : E.fn "Fold" = f at r
  cases r <;> try contradiction
  case lookup => unfold table at ef; split at ef <;> contradiction
  case partialFold => rfl
  case scalar h _ => cases ef; cases h
  case short h _ _ | both h _ _ _ => cases ef; simp at h
  all_goals simp at ef

theorem result {p e a xs v} (ha : pureJSON a = true)
    (els : ∀ x ∈ xs, pureJSON x = true)
    (r : Run .call (.ap (.ap (.fn "Fold") (.lam p e)) (arr [a,arr xs])) v) :
    Chain p e a xs v := by
  generalize ef : E.ap (.fn "Fold") (.lam p e) = f at r
  generalize ea : arr [a,arr xs] = arg at r
  cases r <;> try contradiction
  case map | filter => simp at ef
  case fold h =>
    cases ef
    have eq := arr_inj ea
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl,hx,_⟩ := eq
    cases arr_inj hx
    obtain ⟨u,ev,c⟩ := (chain_iff els).mp h
    cases data_id ha ev
    exact c

theorem budget_spec {m p b input z x} (h : Fits input x) (ok : budget m p b input = some z) :
    ∃ s item n t w a xs, x = arr [a,arr xs] ∧ Fits s a ∧ xs.length ≤ n ∧
      (∀ x ∈ xs, Fits item x) ∧ scan m p b item n s = some (t,w) ∧ z = (.data t,.num w) := by
  simp only [budget,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨pair,hp,shape,hs,_,_,⟨t,w⟩,hz,rfl⟩ := ok
  obtain ⟨a,y,rfl,ha,hy⟩ := pair_ok hp h
  obtain ⟨xs,rfl,len,els⟩ := entries_ok hy hs
  exact ⟨_,_,_,_,_,_,_,rfl,ha,len,els,hz,rfl⟩

theorem budget_result {m p b input z x v e} (ih : Reflects m)
    (h : Fits input x) (hb : Rep b e) (ok : budget m p b input = some z)
    (r : Run .call (.ap (.ap (.fn "Fold") (.lam p e)) x) v) :
    Rep z.1 v := by
  obtain ⟨s,item,n,t,w,a,xs,rfl,ha,len,els,chk,rfl⟩ := budget_spec h ok
  exact .data (scan_result ih hb chk ha len els (result ha.pure (fun _ h => (els _ h).pure) r))
end Wire.Fold
