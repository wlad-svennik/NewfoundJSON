import MeterTrace
namespace Wire.Cost
open Bridge Native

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

theorem body_ok {model go p b a e x z} (pred : Predict model go)
    (hb : Rep b e) (ha : Rep a x) (ok : bodyPrice model p b a = some z) :
    Within (Rep z.1) z.2.val (bindBody go p e x) := by
  simp only [bodyPrice, bind, Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,i,_,ib,_,ia,v,hv,rfl⟩ := ok
  unfold bindBody
  refine charge (Nat.add_le_add (footprint_ok hb ib) (footprint_ok ha ia)) ?_
  split
  · rename_i h
    have r := pred (instantiate_ok hb ha i h) hv
    exact r
  · exact err

theorem scan_cost {m go p b item n s z e a xs} (pred : Predict m go)
    (hb : Rep b e) (ok : Fold.scan m p b item n s = some z) (ha : Fits s a)
    (len : xs.length ≤ n) (els : ∀ x ∈ xs, Fits item x) :
    Within (Rep (.data z.1)) z.2 (reduceItems go p e a xs) := by
  induction n generalizing s z a xs with
  | zero =>
    cases xs <;> try solve | simp at len
    cases ok
    exact charge (Nat.le_refl 1) (ret (n:=0) (.data ha))
  | succ n ih =>
    obtain ⟨t,w,rest,price,tail,rfl⟩ := Fold.scan_step ok
    cases xs with
    | nil =>
      exact (charge (Nat.le_refl 1) (ret (n:=0)
        (Rep.data (Fold.summary_ok (Fold.join_ok (t:=rest.1) (.inl ha)))))).weaken (by dsimp; omega)
    | cons x xs =>
      have step := body_ok pred hb (.data (Fold.args_ok ha (els _ (.head _)))) price
      rw [reduceItems]
      refine charge (Nat.le_refl 2) (bind_ok step ?_)
      intro y hy
      have r := ih tail (Fold.summary_ok hy.info)
        (Nat.le_of_succ_le_succ len) (fun _ h => els _ (.tail _ h))
      exact r.mono (Nat.le_refl _) fun _ hv => .data (Fold.summary_ok (Fold.join_ok (.inr hv.info)))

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

theorem read_fold (a xs) : foldArgs (arr [a,arr xs]) = some ⟨(a,xs),rfl⟩ := by
  change foldArgs (.cell none a (.cell none (arr xs) .nil)) = _
  rw [foldArgs,read_array]; rfl

theorem fold_cost {m go p b input z x e} (pred : Predict m go)
    (hb : Rep b e) (h : Fits input x) (ok : Fold.budget m p b input = some z) :
    Within (Rep z.1) z.2.val (folded go p e x) := by
  obtain ⟨s,item,n,t,w,a,xs,rfl,ha,len,els,chk,rfl⟩ := Fold.budget_spec h ok
  simp only [folded,h.pure,if_true,read_fold]
  exact scan_cost pred hb chk ha len els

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
  if op = "Merge" then .times (volume s) (volume s)
  else if op = "Join" then
    .plus (width s) (match pairArgs s with
      | some p => .times (slotBound p.2) (width p.1)
      | none => .num 0)
  else width s

theorem fee_ok {op : String} {s x out} (h : Fits s x) (ok : primitive op s = some out) :
    primFee op x ≤ (fee op s).val := by
  unfold primFee fee; split
  · exact Nat.mul_le_mul (volume_ok h) (volume_ok h)
  split
  · subst op
    obtain ⟨p,sep,parts,e,rfl,ha,hb,_⟩ := join_args h ok
    rw [e]
    exact Nat.add_le_add (bounds h false false) (Nat.mul_le_mul (slot_ok hb) (bounds ha false false))
  · exact bounds h false false

theorem prim_ok {go s x op out} (runs : Runs go) (h : Fits s x)
    (ok : primitive op s = some out) :
    Within (Rep (.data out)) (fee op s).val (dispatch go (.fn op) x) := by
  have enough : Within (fun _ => True) (fee op s).val (dispatch go (.fn op) x) := by
    have ne : op ≠ "Map" := by intro e; subst op; cases ok
    have nf : op ≠ "Fold" := by intro e; subst op; cases ok
    have ns : op ≠ "Filter" := by intro e; subst op; cases ok
    rw [show dispatch go (.fn op) x = prim op x by simp [dispatch,ne,nf,ns]]
    unfold prim
    refine charge (n:=0) (fee_ok h ok) ?_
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
  | .prim "Fold",.lam p b => some (.ap (.prim "Fold") (.lam p b),.num 0)
  | .ap (.prim "Fold") (.lam p b),.data x => Fold.budget model p b x
  | _,_ => none

theorem eager {model f a z} (ok : price model f a = some z)
    {g} (h : Rep f g) {op} (mem : op ∈ ["If","And","Or"]) : g ≠ .fn op := by
  intro e; subst g
  cases h <;> try cases ok
  case data h => cases h.pure
  case prim =>
    simp at mem; rcases mem with rfl|rfl|rfl <;> cases a <;> cases ok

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

  · cases hf; cases ha with | lam h =>
      cases ok
      exact ret (.ap .prim (.lam h))
  · cases hf with | ap left right =>
    cases left
    cases right with | lam h =>
    exact fold_cost pred h ha.info ok
end Wire.Cost
