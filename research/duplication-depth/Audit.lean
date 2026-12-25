import PatternAudit
namespace Depth.Fast

def walk (c : C) (g : Env) : E → Target → Test
  | .hole i,.one p => match g with
    | none => one false
    | some f => sub (c.kid f i) p
  | .nil,.row _ => one true
  | .pair i u r,.row t =>
      (one (c.allowed t i) &&&? walk c g u (.one (c.kid t i))) &&&? walk c g r (.row t)
  | .node t _ fs,.one p =>
      (one (decide (t ∈ p)) &&&? one (fit c t fs)) &&&? walk c g fs (.row t)
  | .app i j h a b,.one p =>
      let test := each (c.res i h) fun f => each (c.res j h) fun x => link c f x p
      (test &&&? walk c g a (.one (c.res i h))) &&&? walk c g b (.one (c.res j h))
  | .screen t tests out,.one p =>
      (one (decide (t.h.length ≤ c.d)) &&&? walk c g tests (.row t)) &&&? walk c g out (.one p)
  | .invoke x y a b,.one p =>
      (link c x y p &&&? walk c g a (.one [x])) &&&? walk c g b (.one [y])
  | .arith i j h a b,.one p =>
      let test := one (decide (h.length ≤ c.d)) &&&?
        each (c.res i h) fun f => each (c.res j h) fun x => one (decide (Factor f x ∧ numTag h f x ∈ p))
      (test &&&? walk c g a (.one (c.res i h))) &&&? walk c g b (.one (c.res j h))
  | _,_ => one false

@[simp] theorem walk_ok (c g e r) : (walk c g e r).ok = valid c g e r := by
  apply Bool.eq_iff_iff.mpr
  induction e generalizing r <;> cases r <;>
    simp only [walk,valid,both_ok,one_ok,each_ok,sub_ok,link_ok,fit_ok,decide_eq_true_eq,
      Bool.and_eq_true,applies,numbers, *]
  cases g <;> simp

def copies (c : C) := each c.copies fun z =>
  one (decide (z.1.h.length < c.d)) &&&?
  each c.keys fun i =>
    if c.allowed z.1 i then each (c.kid z.1 i) fun t =>
      one (decide (cp c t z.2 ∧ t.up z.2 ∈ c.kid (z.1.up z.2) i))
    else one true

def merges (c : C) := each c.merges fun z => each c.keys fun i =>
  sub (c.kid z.2 i) (c.kid z.1 i) &&&?
  each (c.kid z.1 i) fun x => each (c.kid z.2 i) fun y =>
    one (decide (x.k = K.obj → y.k = K.obj → (x,y) ∈ c.merges))

def call (P : Program) (ev : Evidence) (f a : T) : Test :=
  let c := ev.table
  let r := c.ret f a
  match f.k with
  | .lam =>
    let b := P f.site
    one (decide (b.body.units ≤ f.w)) &&&? pattern ev f a b.pat &&&?
    walk c (some f) (b.body.label f.h) (.one (c.res b.out f.h)) &&&? sub (c.res b.out f.h) r
  | .obj => each c.keys fun i => each (c.kid f i) fun g =>
    if i = 0 then link c g a r else one (decide (g ∈ r))
  | .map => one (decide (StartOK c f a))
  | .part => if a.k = .arr then iterate c f a else one true
  | .fold => saveFold P c f a
  | .reducer => if a.k = .arr ∧ a.w = 2 then foldCheck c f a else one true
  | .filter => one (decide (FilterStart c f a))
  | .select => if a.k = .arr then screen c f a else one true
  | .cond => if a.k = .arr ∧ a.w = 3 then sub (c.kid a 1) r &&&? sub (c.kid a 2) r else one true
  | .merge => if a.k = .arr ∧ a.w = 2 then
      each (c.kid a 0) fun x => each (c.kid a 1) fun y =>
        one (decide (x.k = K.obj → y.k = K.obj → (x,y) ∈ c.merges ∧ x ∈ r))
    else one true
  | .test => one (decide (fresh f.h.length ∈ r))
  | _ => one true

theorem copies_ok (c) : (copies c).ok = true ↔ copiesOK c := by
  simp only [copies,copiesOK,each_ok,both_ok,one_ok,decide_eq_true_eq]
  apply forall_congr';intro z;apply forall_congr';intro _
  apply and_congr_right;intro _
  apply forall_congr';intro i;apply forall_congr';intro _
  split <;> simp [*]

theorem merges_ok (c) : (merges c).ok = true ↔ mergesOK c := by
  simp only [merges,mergesOK,each_ok,both_ok,sub_ok,one_ok,decide_eq_true_eq]

theorem call_ok (P ev f a) : (call P ev f a).ok = audit P ev.table f a := by
  apply Bool.eq_iff_iff.mpr
  unfold call audit
  cases f.k <;> simp only [both_ok,each_ok,one_ok,decide_eq_true_eq,pattern_ok,walk_ok,sub_ok,
    LamOK,TableOK,IfOK,mergeCall,saveFold]
  · apply forall_congr';intro i;apply forall_congr';intro _
    apply forall_congr';intro t;apply forall_congr';intro _
    split <;> simp [*]
  · split <;> simp [*]
  · split <;> simp_all [and_imp]
  · split
    · rename_i h; simp only [each_ok,one_ok,decide_eq_true_eq,h.1,h.2,true_implies]
    · simp_all [and_imp]
  · split <;> simp [*]
  · split
    · rename_i h; simp only [foldCheck_ok,h.1,h.2,true_implies]
    · simp_all [and_imp]

def verify (s : Source) (d : Nat) (ev : Evidence) : Test :=
  let c := ev.table
  one (decide (c.n ≤ s.size ∧ s.expr.units ≤ s.size ∧ c.d = d)) &&&?
  (copies c &&&? merges c &&&? each c.calls (fun z => call s.program ev z.1 z.2)) &&&?
  walk c none (s.expr.label []) (.one ev.root)

theorem verify_eq (s d ev) : (verify s d ev).ok = Depth.verify s d ev := by
  apply Bool.eq_iff_iff.mpr
  simp only [verify,Depth.verify,accept,both_ok,each_ok,one_ok,decide_eq_true_eq,walk_ok,
    copies_ok,merges_ok,call_ok,Has,Good,Checks,and_assoc]

#print axioms verify_eq
end Depth.Fast
