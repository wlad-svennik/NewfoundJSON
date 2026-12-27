/- Closure of estimates under application and data construction. A single
   bound covers the array traversals of both Map and Fold. -/
import Potential
namespace Hierarchy
open Bridge Phase
variable {m i : Nat} {x y e v : E} {a b : D i} {k : Option String}

def consB (i) (k : Option String) (a b : D i) :=
  bump i (plus i a b) (keyLen k + 1)

theorem cons_ready (l : Ready m i a x) (r : Ready m i b y)
    (len : ∀ {v w}, Limited m eval y v w → ar (.cell k x v) ≤ m) :
    Ready m i (consB i k a b) (.cell k x y) := by
  have u : Below i a (consB i k a b) := (Below.left ..).trans (raise ..)
  have z : Below i b (consB i k a b) := (Below.right ..).trans (raise ..)
  refine ⟨?_,?_⟩
  · have := l.1; have := r.1
    simp only [sz,consB,bump_num,read_plus]; omega
  rw [Parts]
  refine ⟨?_,parts_mono u l.2,parts_mono z r.2⟩
  intro v w t
  cases t with
  | cell j h =>
    obtain ⟨p,s⟩ := parts_root l.2 j
    obtain ⟨q,d⟩ := parts_root r.2 h
    have t := len h
    cases k <;> simp only [ar] at t <;>
      refine ⟨cell_val (grow p u) (grow q z) (by simp only [ar];exact t) ?_,?_⟩ <;>
      have := p.size <;> have := q.size <;>
      simp only [sz,consB,bump_num,read_plus] <;> omega

def appB (i) (F : D (i+1)) (a : D i) :=
  bump i (plus i (invoke i F a) a) (read (i+1) F + read i a + 2)

theorem app_ready {F : D (i+1)} (l : Ready m (i+1) F x) (r : Ready m i a y) :
    Ready m i (appB i F a) (.ap x y) := by
  have u : Below i (invoke i F a) (appB i F a) := (Below.left ..).trans (raise ..)
  have z : Below i a (appB i F a) := (Below.right ..).trans (raise ..)
  refine ⟨?_,?_⟩
  · have := l.1; have := r.1
    simp only [sz,appB,bump_num,read_plus]; omega
  simp only [Parts]
  intro v w t
  cases t with
  | strict f s c =>
    obtain ⟨p,g⟩ := parts_root l.2 f
    obtain ⟨q,d⟩ := parts_root r.2 s
    obtain ⟨v',b⟩ := invoke_ok p q c
    exact ⟨grow v' u, by simp only [appB,bump_num,read_plus]; omega⟩
  | lazy o f c =>
    have g := (parts_root l.2 f).2
    obtain ⟨a',b⟩ := lazy_ok o r.2 c
    exact ⟨grow a' z,by simp only [appB,bump_num,read_plus]; omega⟩

theorem nil_ready (m i) : Ready m i (K i 1) .nil :=
  val_ready (from_data (v:=.nil) rfl trivial (Nat.le_refl 1) i)

theorem ar_arr (xs : List E) : ar (arr xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    change ar (arr r) + 1 = _
    rw [ih];rfl

theorem ar_eval {cap} {xs : List E} {v w} (t : Counted cap eval (arr xs) v w) : ar v = xs.length := by
  induction xs generalizing v w with
  | nil => change Counted cap _ .nil _ _ at t; cases t; rfl
  | cons x xs ih =>
    change Counted cap _ (.cell none x (arr xs)) _ _ at t
    cases t with
    | cell _ r => rw [ar,ih r]; rfl

theorem arr_cons {xs : List E} (l : Ready m i a x) (r : Ready m i b (arr xs))
    (h : xs.length+1 ≤ m) :
    Ready m i (consB i none a b) (arr (x::xs)) := by
  refine cons_ready l r ?_
  intro v w t
  rw [ar,ar_eval t];exact h

theorem arr_len {xs : List E} (r : V m i a (arr xs)) : xs.length ≤ m := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    have h := r.narrow
    change Narrow _ (.cell none x (arr xs)) at h
    rw [Narrow,ar,ar_arr] at h
    exact h.2.2

def pairB (i) (a b : D i) := consB i none a (consB i none b (K i 1))

theorem pair_ready (l : Ready m i a x) (r : Ready m i b y) (p : 2 ≤ m) :
    Ready m i (pairB i a b) (arr [x,y]) :=
  arr_cons l (arr_cons r (nil_ready ..) (by simp; omega)) p

/-- A single step covers either a map cons or a left fold. The previous
    state is shared by a bound variable when this expression is iterated. -/
def stepB (i) (F : D (i+1)) (a t : D i) :=
  plus i t (plus i (appB i F (pairB i t a)) (consB i none (appB i F a) t))

def iterB (i) (F : D (i+1)) (a : D i) : Nat → D i
  | 0 => bump i a (read (i+1) F + 8)
  | n+1 => stepB i F a (iterB i F a n)

theorem iter_mono {F : D (i+1)} {n k : Nat} (p : n ≤ k) :
    Below i (iterB i F a n) (iterB i F a k) := by
  induction p with
  | refl => exact Below.refl _
  | step _ ih => exact ih.trans (Below.left ..)

theorem fold_ready {F : D (i+1)} {f xs n}
    (hf : V m (i+1) F f) (s : Ready m i (iterB i F a n) e)
    (r : V m i a (arr xs)) (p : 2 ≤ m) :
    Ready m i (iterB i F a (n+xs.length)) (foldExpr f e xs) := by
  induction xs generalizing n e with
  | nil => exact s
  | cons x xs ih =>
    rw [foldExpr,List.length_cons,show n+(xs.length+1) = n+1+xs.length by omega]
    apply ih _ (val_tail r)
    have g := app_ready (val_ready hf) (pair_ready s (val_ready (val_head r)) p)
    exact grow_ready g ((Below.left ..).trans (Below.right ..))

theorem map_ready {F : D (i+1)} {f xs}
    (hf : V m (i+1) F f) (r : V m i a (arr xs)) :
    Ready m i (iterB i F a xs.length) (arr (xs.map (.ap f))) := by
  induction xs with
  | nil =>
    apply val_ready
    refine ⟨?_,trivial,.nil,?_⟩
    · simp [arr,sz, iterB]; omega
    · cases i <;> trivial
  | cons x xs ih =>
    have g := app_ready (val_ready hf) (val_ready (val_head r))
    have h := arr_cons g (ih (val_tail r)) (by rw [List.length_map]; exact arr_len r)
    exact grow_ready h ((Below.right ..).trans (Below.right ..))

variable {h : Nat} {X : Type} {c : Ctx X}

theorem Paid.consB {a b : F X i} (l : Paid h c i a) (r : Paid h c i b)
    (hi : i ≤ h) (k) :
    Paid h c i (fun n x => Hierarchy.consB i k (a n x) (b n x)) :=
  (l.add r).add (.lit (.const _) i hi)

theorem Paid.appB {a : F X i} {f : F X (i+1)} (l : Paid h c (i+1) f)
    (r : Paid h c i a) (hi : i+1 ≤ h) :
    Paid h c i (fun n x => Hierarchy.appB i (f n x) (a n x)) := by
  have q : i ≤ h := by omega
  have v := (l.ap r hi).add (l.ap (.lit (.const 0) i q) hi)
  exact ((v.add (.lit (.const 1) i q)).add r).add
    ((((l.q hi).add (r.q q)).add (.lit (.const 2) 0 (by omega))).up q)

theorem paid_iter (l : i+2 ≤ h) :
    Paid h c (i+2) (fun n _ f a => iterB i f a n) := by
  let C := More (More c (i+1)) i
  have q : i ≤ h := by omega
  have t : i+1 ≤ h := by omega
  have f : Paid h C (i+1) (fun _ x => x.1.2) := .var (.old .arg)
  have a : Paid h C i (fun _ x => x.2) := .var .arg
  have first : Paid h C i (fun _ x => iterB i x.1.2 x.2 0) :=
    a.add (((f.q t).add (.lit (.const 8) 0 (by omega))).up q)
  have step : Paid h C (i+1) (fun _ x => stepB i x.1.2 x.2) := by
    have v : Paid h (More C i) i (fun _ x => x.2) := .var .arg
    have pair := v.consB ((a.wk i).consB (.lit (.const 1) i q) q none) q none
    exact Paid.lam t (v.add (((f.wk i).appB pair t).add
      (((f.wk i).appB (a.wk i) t).consB v q none)))
  apply Paid.lam (f:=fun n x a => iterB i x.2 a n) l
  apply Paid.lam (c:=More c (i+1)) (f:=fun n x => iterB i x.1.2 x.2 n) t
  obtain ⟨p,pp,pb⟩ := first
  obtain ⟨s,sp,sb⟩ := step
  refine ⟨_,.add pp (.mul .input (.add sp (.const 1))),?_⟩
  intro n
  suffices ∀ k, B h C i (fun x => iterB i x.1.2 x.2 k) (p n + k * (s n + 1)) from this n
  intro k
  induction k with
  | zero => simpa using pb n
  | succ k ih =>
    exact (B.ap t (sb n) ih).le (by rw [wt,if_neg (by omega),Nat.succ_mul]; omega)
end Hierarchy
