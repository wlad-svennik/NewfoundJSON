import MeterTrace
namespace Wire.Cost
open Bridge Native

abbrev Estimate := A × B
abbrev Model := A → Option Estimate

def Predict (model : Model) (go : Runner) : Prop := ∀ {a e z},
    Rep a e → model a = some z → Within (Rep z.1) z.2.val (go e)

/-- Reuse a proved output shape when the meter and the native rules
    share the same call. The cost and error obligations remain separate. -/
theorem Within.relabel {P Q : E → Prop} {n r} (w : Within P n r)
    (f : ∀ {x}, Hit r x → Q x) : Within Q n r := by
  refine ⟨w.1,?_⟩
  have h := w.2
  split at h <;> try contradiction
  · trivial
  · rename_i e; exact f e

def bodyPrice (model : Model) (p : P) (b a : A) : Option Estimate := do
  let name ← match p with
    | .hi x | .lo x => some x
    | _ => none
  let ub ← footprint b
  let ua ← footprint a
  let z ← model (sub name a b)
  return (z.1, .plus (.plus ub ua) z.2)

theorem body_ok {model go p b a e x z} (pred : Predict model go)
    (hb : Rep b e) (ha : Rep a x) (ok : bodyPrice model p b a = some z) :
    Within (Rep z.1) z.2.val (bindBody go p e x) := by
  cases p <;> try cases ok
  all_goals simp only [bodyPrice, bind, Option.bind_eq_some,Option.pure_def,
    Option.some.injEq,reduceCtorEq] at ok
  all_goals
    obtain ⟨_,rfl,_,ib,_,ia,v,hv,rfl⟩ := ok
    unfold bindBody
    refine charge (Nat.add_le_add (footprint_ok hb ib) (footprint_ok ha ia)) ?_
    split
    · rename_i h
      rw [bindArgs] at h; split at h <;> try contradiction
      cases h; exact pred (subst_ok hb ha _) hv
    · exact err

def scanBound : S → B
  | .obj fs => slotBound fs
  | s => volume s

theorem scan_le {s fs} (h : Fits s (.obj fs)) : slots fs ≤ (scanBound s).val := by
  cases s <;> try exact Nat.le_trans (slot_le _) (Nat.le_trans (Nat.le_add_left _ 1) (volume_ok h))
  case obj =>
    rw [Fits] at h
    obtain ⟨_,e,q⟩ := h; cases e; exact slot_ok q

theorem plain_ok {go s t g x out} (runs : Runs go) (h : Fits s g) (p : Fits t x)
    (ok : project s t = some out) :
    Within (Rep (.data out)) (scanBound s).val (dispatch go g x) := by
  have enough : Within (fun _ => True) (scanBound s).val (dispatch go g x) := by
    have pure := h.pure
    unfold dispatch; split <;> try solve | cases pure | exact err
    · unfold lookup
      refine charge (n:=0) (scan_le h) ?_
      split
      · exact err
      split
      · exact ret trivial
      · exact err
    · simp [pureJSON] at pure
  exact enough.relabel fun r => .data (project_ok h p ok (dispatch_hit runs r))

def fee (op : String) (s : S) : B :=
  if op = "Merge" then .times (volume s) (volume s) else width s

theorem fee_ok {op : String} {s x} (h : Fits s x) : primFee op x ≤ (fee op s).val := by
  unfold primFee fee; split
  · exact Nat.mul_le_mul (volume_ok h) (volume_ok h)
  · exact bounds h false false

theorem prim_ok {go s x op out} (runs : Runs go) (h : Fits s x)
    (ok : primitive op s = some out) :
    Within (Rep (.data out)) (fee op s).val (dispatch go (.fn op) x) := by
  have enough : Within (fun _ => True) (fee op s).val (dispatch go (.fn op) x) := by
    have ne : op ≠ "Map" := by intro e; subst op; cases ok
    rw [show dispatch go (.fn op) x = prim op x by simp [dispatch,ne]]
    unfold prim
    refine charge (n:=0) (fee_ok h) ?_
    split
    · exact err
    split
    · exact ret trivial
    · exact err
  exact enough.relabel fun r => .data (prim_call h ok (dispatch_hit runs r))

def price (model : Model) (f a : A) : Option Estimate :=
  match f,a with
  | .lam p b,_ => bodyPrice model p b a
  | .data s,.data t => (fun u => (A.data u,scanBound s)) <$> project s t
  | .prim op,.data s => (fun u => (A.data u,fee op s)) <$> primitive op s
  | .cell none (.data (.obj fs)) (.lam p b),.data t =>
    match bodyPrice model p b (.data t) with
    | some (.data u,w) => some (.data (joinShape (hitShape fs) u),.plus (slotBound fs) w)
    | _ => none
  | _,_ => none

theorem eager {model f a z} (ok : price model f a = some z)
    {g} (h : Rep f g) : g ≠ .fn "If" := by
  intro e; subst g
  cases h <;> try cases ok
  case data h => cases h.pure
  case prim => cases a <;> cases ok

theorem price_ok {model go f a z g x} (pred : Predict model go) (runs : Runs go)
    (hf : Rep f g) (ha : Rep a x) (ok : price model f a = some z) :
    Within (Rep z.1) z.2.val (dispatch go g x) := by
  unfold price at ok
  split at ok <;> try contradiction
  · cases hf with | lam h => exact body_ok pred h ha ok
  · rw [Option.map_eq_some] at ok
    obtain ⟨_,e,rfl⟩ := ok
    exact plain_ok runs hf.info ha.info e
  · rw [Option.map_eq_some] at ok
    obtain ⟨_,e,rfl⟩ := ok
    cases hf
    exact prim_ok runs ha.info e
  · split at ok <;> try contradiction
    rename_i u w hbody
    cases ok
    cases hf with | cell left right =>
    have h := left.info
    rw [Fits] at h
    obtain ⟨fs,rfl,hs⟩ := h
    cases right with | lam hb =>
    have bd := body_ok pred hb ha hbody
    rw [dispatch,lookup]
    refine charge (slot_ok hs) ?_
    split
    · exact err
    · rename_i t _
      have eq := t.property
      rw [eq] at hs
      split
      · rename_i key
        unfold keyLookup at key; split at key <;> try contradiction
        exact ret (.data (either_ok (.inl (hit_ok hs (find_mem key)))))
      · exact bd.mono (Nat.le_refl _) (fun _ q => .data (either_ok (.inr q.info)))

end Wire.Cost
