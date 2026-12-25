import Meter
namespace Wire.Cost
open Bridge Native

/-- A successful measured evaluation has a derivation in the same named
    semantics as Native.run. This statement requires no size estimate. -/
def Hit (r : R) (x : E) := r.result = some (.ok x)
def Runs (go : Runner) := ∀ {e v}, Hit (go e) v → Run .eval e v

theorem next_hit {r f v} (h : Hit (next r f) v) : ∃ x, Hit r x ∧ Hit (f x) v := by
  unfold next at h
  split at h
  · exact ⟨_,by assumption,h⟩
  · rename_i bad; exact (bad v h).elim

theorem bind_hit {go p b x v} (ih : Runs go) (h : Hit (bindBody go p b x) v) :
    ∃ bs, bindArgs p x = some bs ∧ Run .eval (replace (dict bs) b) v := by
  unfold bindBody at h; split at h
  · exact ⟨_,by assumption,ih h⟩
  · cases h

theorem lookup_hit {go fs fb x v} (ih : Runs go) (h : Hit (lookup go fs fb x) v) :
    ∃ xs, fs = fields xs ∧ Run .call (.ap (table xs fb) x) v := by
  unfold lookup at h; split at h <;> try cases h
  rename_i t _
  refine ⟨t.val,t.property,?_⟩
  split at h
  · rename_i e; cases h; exact Native.hit _ e
  · rename_i miss
    split at h <;> try cases h
    obtain ⟨_,bind,run⟩ := bind_hit ih h
    exact .fallback miss bind run

theorem loop_hit {go g xs v} (ih : Runs go) (h : Hit (loop go g xs) v) :
    ∃ ys, v = arr ys ∧ Run .eval (arr (xs.map (E.ap g))) v := by
  induction xs generalizing v with
  | nil => cases h; exact ⟨[],rfl,.nil⟩
  | cons x xs it =>
    rw [loop] at h
    obtain ⟨y,hy,tail⟩ := next_hit (r:=go (.ap g x)) (f:=fun y =>
      next (loop go g xs) fun ys => give (.cell none y ys)) h
    obtain ⟨ys,ht,hv⟩ := next_hit tail
    obtain ⟨zs,rfl,rt⟩ := it ht
    cases hv
    exact ⟨y::zs,rfl,.cell (ih hy) rt⟩

theorem prim_hit {op x v} (h : Hit (prim op x) v) :
    Run .call (.ap (.fn op) x) v := by
  unfold prim at h; split at h <;> try cases h
  split at h <;> try solve | cases h
  rename_i u _
  cases h
  exact u.property

theorem dispatch_hit {go g x v} (ih : Runs go) (h : Hit (dispatch go g x) v) :
    Run .call (.ap g x) v := by
  unfold dispatch at h; split at h <;> try solve | cases h
  · obtain ⟨_,bind,run⟩ := bind_hit ih h; exact .beta bind run
  · obtain ⟨_,rfl,r⟩ := lookup_hit ih h; exact r
  · obtain ⟨_,rfl,r⟩ := lookup_hit ih h; exact r
  · unfold mapped at h
    split at h <;> try solve | cases h
    rename_i u _
    obtain ⟨_,rfl,r⟩ := loop_hit ih h
    rw [u.property]; exact .map r
  · split at h <;> try solve | cases h
    cases h; exact .partialMap (by assumption)
  · exact prim_hit h

theorem invoke_hit {go f a g v arg} (ih : Runs go) (rf : Run .eval f g)
    (ra : ∀ {x}, Hit (arg ()) x → Run .eval a x)
    (h : Hit (invoke go g a arg) v) : Run .eval (.ap f a) v := by
  unfold invoke at h
  split at h
  · unfold choose at h
    split at h <;> try solve | cases h
    rename_i c x y
    change Hit (next (go c) _) v at h
    obtain ⟨_,hc,branch⟩ := next_hit h
    split at branch <;> try solve | cases branch
    · exact .lazy (xs:=[c,x,y]) (by simp) rf (.branchT (ih hc) (ih branch))
    · exact .lazy (xs:=[c,x,y]) (by simp) rf (.branchF (ih hc) (ih branch))
  · obtain ⟨_,ha,hd⟩ := next_hit (r:=arg ()) (f:=dispatch go g) h
    exact .strict rf (ra ha) (dispatch_hit ih hd)

theorem tree_runs {go} (ih : Runs go) : Runs (tree go) := by
  intro e v h
  induction e generalizing v <;> simp only [tree] at h <;> try solve | cases h
  case lit => cases h; exact .literal
  case fn => cases h; exact .builtin
  case lam => cases h; exact .lambda
  case nil => cases h; exact .nil
  case ref i => exact .global (i h)
  case obj x i =>
    obtain ⟨_,p,q⟩ := next_hit (r:=tree go x) (f:=fun y => give (.obj y)) h
    cases q; exact .object (i p)
  case cell k x y i j =>
    obtain ⟨_,p,q⟩ := next_hit (r:=tree go x) (f:=fun a =>
      next (tree go y) fun b => give (.cell k a b)) h
    obtain ⟨_,s,t⟩ := next_hit q
    cases t; exact .cell (i p) (j s)
  case ap f a i j =>
    obtain ⟨_,p,q⟩ := next_hit (r:=tree go f) (f:=fun g =>
      invoke go g a (fun _ => tree go a)) h
    exact invoke_hit ih (i p) (fun {_} h => j h) q

theorem eval_runs (m) : Runs (eval m) := by
  induction m with
  | zero => intro _ _ h; cases h
  | succ m ih => exact tree_runs ih

theorem execute_hit {go δ ds t v} (ih : Runs go) (h : Hit (execute go δ ds t) v) :
    Exec δ ds t v := by
  induction ds generalizing δ with
  | nil => exact .done (ih h)
  | cons a ds i =>
    rcases a with ⟨k,e⟩
    rw [execute] at h
    obtain ⟨_,p,q⟩ := next_hit h
    exact .more (ih p) (i q)

theorem run_hit {m input ds t v} (h : Hit (run m input ds t) v) :
    Exec emptyDefs (("INPUT",input)::ds) t v := execute_hit (eval_runs m) h
end Wire.Cost
