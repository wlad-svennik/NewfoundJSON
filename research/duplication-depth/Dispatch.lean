import Merge
import Filtering
import Folding
namespace Depth
set_option synthInstance.maxSize 1024

abbrev TableOK (c : C) (f a : T) :=
  ∀ i ∈ c.keys, ∀ g ∈ c.kid f i,
    if i = 0 then c.link g a (c.ret f a) else g ∈ c.ret f a

abbrev StartOK (c : C) (f a : T) :=
  f.part ∈ c.ret f a ∧ c.allowed f.part 0 = true ∧ a ∈ c.kid f.part 0

abbrev FilterStart (c : C) (f a : T) :=
  f.select ∈ c.ret f a ∧ c.allowed f.select 0 = true ∧ a ∈ c.kid f.select 0

abbrev IfOK (c : C) (f a : T) := a.k = K.arr → a.w = 3 →
    C.sub (c.kid a 1) (c.ret f a) ∧ C.sub (c.kid a 2) (c.ret f a)

def audit (P : Program) (c : C) (f a : T) : Bool :=
  match f.k with
  | .lam => decide (LamOK c (P f.site) f a)
  | .obj => decide (TableOK c f a)
  | .map => decide (StartOK c f a)
  | .part => decide (a.k = K.arr → IterOK c f a)
  | .fold => decide (FoldStart P c f a)
  | .reducer => decide (a.k = K.arr → a.w = 2 → FoldOK c f a)
  | .filter => decide (FilterStart c f a)
  | .select => decide (a.k = K.arr → FilterOK c f a)
  | .cond => decide (IfOK c f a)
  | .merge => decide (a.k = K.arr → a.w = 2 → mergeCall c f a)
  | .test => decide (fresh f.h.length ∈ c.ret f a)
  | _ => true

abbrev Checks (P : Program) (c : C) :=
  copiesOK c ∧ mergesOK c ∧ ∀ p ∈ c.calls, audit P c p.1 p.2 = true

/-- Dispatch on two nodes. Slots 0 and 1 are the first two array elements.
    For tables, 0 denotes the fallback and positive numbers denote keys.
    Scalar tests abstract both Boolean results. Unsuccessful operations
    need no transition. Conditional calls may select unevaluated children. -/
inductive Call (P : Program) : T → Nat → E → T → Nat → E → E → Prop where
  | beta : f.k = K.lam → fs.data = true → xs.data = true →
      Bind (P f.site).pat (.node a y xs) fs u →
      Fill u ((P f.site).body.label f.h) z r → Call P f x fs a y xs z
  | field : f.k = K.obj → i ≠ 0 → Take i fs z rest → Call P f x fs a y xs z
  | fallback : f.k = K.obj → Take 0 fs (.node g b gs) rest →
      Call P f x fs a y xs (.invoke g a (.node g b gs) (.node a y xs))
  | test : f.k = K.test → Call P f x fs a y xs (.node (fresh f.h.length) 0 .nil)
  | branch : f.k = K.cond → a.k = K.arr → a.w = 3 → (i = 1 ∨ i = 2) →
      Take i xs z rest → Call P f x fs a y xs z
  | start : f.k = K.map →
      Call P f x fs a y xs (.node f.part 0 (.pair 0 (.node a y xs) .nil))
  | iter : f.k = K.part → a.k = K.arr → gs.data = true →
      Walk a g (.node g b gs) xs zs →
      Call P f x (.pair 0 (.node g b gs) .nil) a y xs (.node (f.array a.w) 0 zs)
  | save : f.k = K.fold →
      Call P f x fs a y xs (.node f.reducer 0 (.pair 0 (.node a y xs) .nil))
  | fold : f.k = K.reducer → a.k = K.arr → a.w = 2 → t.k = K.arr →
      gs.data = true → Chain f t g (.node g b gs) xs acc z →
      Call P f x (.pair 0 (.node g b gs) .nil) a y
        (.pair 0 acc (.pair 1 (.node t j xs) .nil)) z
  | predicate : f.k = K.filter →
      Call P f x fs a y xs (.node f.select 0 (.pair 0 (.node a y xs) .nil))
  | filter : f.k = K.select → a.k = K.arr → gs.data = true → xs.data = true →
      Walk (a.up 0) g (.node g b gs) (xs.copy 0) ts → Retain 0 0 (xs.copy 0) ys →
      Call P f x (.pair 0 (.node g b gs) .nil) a y xs
        (.screen (f.mask a.w) ts (.node (f.array ys.keys.length) 0 ys))
  | merge : f.k = K.merge → a.k = K.arr → a.w = 2 →
      t.k = K.obj → u.k = K.obj → Blend l r both →
      Call P f x fs a y (.pair 0 (.node t j l) (.pair 1 (.node u k r) .nil)) (.node t j both)

variable {P : Program} {c : C}
theorem checked {f a} (ck : Checks P c) (h : (f,a) ∈ c.calls) :
    audit P c f a = true := ck.2.2 (f,a) h

theorem invoke_ok {g a : T} {p u v} (h : c.link g a p) (hu : Has c u [g])
    (hv : Has c v [a]) : Has c (.invoke g a u v) p := by
  change ((decide (c.link g a p) && _) && _) = true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,hu⟩,hv⟩

theorem Call.sound {f x fs a y xs z} (ck : Checks P c)
    (run : Call P f x fs a y xs z) (dem : (f,a) ∈ c.calls)
    (gf : Has c (.node f x fs) [f]) (ga : Has c (.node a y xs) [a]) :
    Has c z (c.ret f a) ∧ μ c z ≤ μ c (.node f x fs) + μ c (.node a y xs) := by
  have ok := checked ck dem
  obtain ⟨⟨_,ff⟩,sf⟩ := node_ok.mp gf
  obtain ⟨⟨_,af⟩,sa⟩ := node_ok.mp ga
  have lr := root_le (c := c) (t := f) (b := x) (r := fs)
  have rr := root_le (c := c) (t := a) (b := y) (r := xs)
  cases run with
  | beta hf _ vd bind fill =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    obtain ⟨g,m⟩ := Depth.beta (v := .node a y xs) ck.1 hf ok sf vd ga bind fill
    have h := Nat.mul_le_mul_right (W c f.h.length) (show 1+f.pad ≤ 1+f.pad+x by omega)
    exact ⟨g, by simp only [μ] at m ⊢; omega⟩
  | field hf hi tk =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    obtain ⟨⟨k,gv⟩,_⟩ := tk.row sf
    exact ⟨widen gv (fun t ht => by simpa [hi] using ok _ (allowed_mem k) t ht),
      by have := tk.cost c; omega⟩
  | fallback hf tk =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    obtain ⟨⟨k,gv⟩,_⟩ := tk.row sf
    have h := ok 0 (allowed_mem k) _ (node_ok.mp gv).1.1
    simp only [if_true] at h
    exact ⟨invoke_ok h (narrow gv) ga,by have m := tk.cost c; simp only [μ] at m lr ⊢; omega⟩
  | test hf =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    have fw := ff.1
    refine ⟨node_ok.mpr ⟨⟨ok, ⟨by simpa using fw, by simp [fresh,scalar]⟩⟩,rfl⟩,?_⟩
    have m := Nat.le_mul_of_pos_left (W c f.h.length) (show 0 < 1+f.pad+x by omega)
    simp only [μ,fresh_len, show (fresh f.h.length).pad = 0 by rfl,Nat.add_zero,Nat.one_mul]
    omega
  | branch hf ha hw hi tk =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    have s := ok ha hw
    have v := (tk.row sa).1.2
    exact ⟨widen v (by rcases hi with rfl | rfl; exact s.1; exact s.2),
      by have := tk.cost c; omega⟩
  | start hf =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    refine ⟨node_ok.mpr ⟨⟨ok.1, ⟨ff.1,by simp [T.part]⟩⟩,
      pair_ok.mpr ⟨⟨ok.2.1,widen ga (by simpa [C.sub] using ok.2.2)⟩,rfl⟩⟩,?_⟩
    have m := Nat.le_mul_of_pos_left (W c f.h.length) (show 0 < 1+f.pad+x by omega)
    simp only [μ, show f.part.pad = 0 by rfl, show f.part.h = f.h by rfl, Nat.add_zero,Nat.one_mul]
    omega
  | iter hf ha vd walk =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    have gv := (pair_ok.mp sf).1.2
    obtain ⟨g,m⟩ := iterate ck.1 walk (ok ha) vd (narrow gv) (node_ok.mp gv).1.1 ha af ff.1 sa
    have u := Nat.le_mul_of_pos_left (W c f.h.length) (show 0 < 1+f.pad+x by omega)
    have w := Nat.le_mul_of_pos_left (W c a.h.length) (show 0 < 1+a.pad+y by omega)
    exact ⟨g,by simp only [μ] at m ⊢; omega⟩
  | save hf =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    obtain ⟨_,_,ret,allow,k⟩ := ok
    refine ⟨node_ok.mpr ⟨⟨ret, ⟨ff.1,by simp [T.reducer]⟩⟩,
      pair_ok.mpr ⟨⟨allow,widen ga (by simpa [C.sub] using k)⟩,rfl⟩⟩,?_⟩
    have m := Nat.le_mul_of_pos_left (W c f.h.length) (show 0 < 1+f.pad+x by omega)
    simp only [μ, show f.reducer.pad = 0 by rfl, show f.reducer.h = f.h by rfl,
      Nat.add_zero,Nat.one_mul];omega
  | fold hf ha hw ht dv run =>
    rename_i t gs g b xs acc j
    simp only [audit,hf,decide_eq_true_eq] at ok
    obtain ⟨⟨_,seed⟩,tail⟩ := pair_ok.mp sa
    obtain ⟨⟨_,items⟩,_⟩ := pair_ok.mp tail
    obtain ⟨⟨mt,fit⟩,sx⟩ := node_ok.mp items
    have gv := (pair_ok.mp sf).1.2
    have two := (af.2 ha).1
    rw [hw] at two
    obtain ⟨r,m⟩ := fold_sound ck.1 run (ok ha hw) ff.1 two dv (narrow gv)
      (node_ok.mp gv).1.1 seed mt ht fit sx
    have u := Nat.le_mul_of_pos_left (W c f.h.length) (show 0 < 1+f.pad+x by omega)
    have w := Nat.le_mul_of_pos_left (W c t.h.length) (show 0 < 1+t.pad+j by omega)
    exact ⟨r,by simp only [μ] at m ⊢;omega⟩
  | predicate hf =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    refine ⟨node_ok.mpr ⟨⟨ok.1, ⟨ff.1,by simp [T.select]⟩⟩,
      pair_ok.mpr ⟨⟨ok.2.1,widen ga (by simpa [C.sub] using ok.2.2)⟩,rfl⟩⟩,?_⟩
    have m := Nat.le_mul_of_pos_left (W c f.h.length) (show 0 < 1+f.pad+x by omega)
    simp only [μ, show f.select.pad = 0 by rfl, show f.select.h = f.h by rfl, Nat.add_zero,Nat.one_mul]
    omega
  | filter hf ha vd dx tests keep =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    have gv := (pair_ok.mp sf).1.2
    obtain ⟨g,m⟩ := filter_sound ck.1 (ok ha) tests keep vd (narrow gv)
      (node_ok.mp gv).1.1 ha af ff.1 sa dx
    have u := Nat.le_mul_of_pos_left (W c f.h.length) (show 0 < 1+f.pad+x by omega)
    have w := Nat.le_mul_of_pos_left (W c a.h.length) (show 0 < 1+a.pad+y by omega)
    exact ⟨g,by simp only [μ] at m ⊢; omega⟩
  | merge hf ha hw ht hu mix =>
    simp only [audit,hf,decide_eq_true_eq] at ok
    obtain ⟨⟨_,v1⟩,tail⟩ := pair_ok.mp sa
    obtain ⟨⟨_,v2⟩,_⟩ := pair_ok.mp tail
    obtain ⟨⟨i1,fit⟩,g1⟩ := node_ok.mp v1
    obtain ⟨⟨i2,_⟩,g2⟩ := node_ok.mp v2
    obtain ⟨m,k⟩ := ok ha hw _ i1 _ i2 ht hu
    obtain ⟨go,mo⟩ := mix.sound ck.2.1 ht hu m g1 g2
    exact ⟨node_ok.mpr ⟨⟨k,⟨fit.1,by simp [ht]⟩⟩,go⟩,by simp only [μ]; omega⟩

end Depth
