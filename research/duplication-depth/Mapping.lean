import Binding
namespace Depth

def callback (a : T) (i : Nat) (v : E) : E :=
  if 1 < a.w then v.copy (-(i:Int)-1) else v

/-- Map creates calls and moves the input elements. No hypothesis about
    the callback's behaviour (or which type of function it is) occurs here. -/
inductive Walk (a g : T) (v : E) : E → E → Prop where
  | nil : Walk a g v .nil .nil
  | next : Walk a g v xs ys →
      Walk a g v (.pair i (.node t b fs) xs)
        (.pair i (.invoke (a.cb g i) t (callback a i v) (.node t b fs)) ys)

abbrev Links (c : C) (f a out : T) :=
  ∀ g ∈ c.kid f 0, ∀ i ∈ List.range a.w,
    (1 < a.w → cp c g (-(i:Int)-1)) ∧
    c.allowed out i = true ∧
    ∀ t ∈ c.kid a i, c.link (a.cb g i) t (c.kid out i)

abbrev IterOK (c : C) (f a : T) :=
  f.array a.w ∈ c.ret f a ∧ Links c f a (f.array a.w)

def scale (c : C) (a : T) : Nat := if 1 < a.w then c.n+1 else 1
variable {c : C} {a f g : T} {v xs ys : E}

theorem callback_ok (ck : copiesOK c) (dv : v.data = true)
    (gv : Has c v [g]) {i : Nat} (e : 1 < a.w → cp c g (-(i:Int)-1)) :
    Has c (callback a i v) [a.cb g i] ∧ scale c a * μ c (callback a i v) ≤ μ c v := by
  by_cases h : 1 < a.w
  · simpa only [callback,scale,T.cb,if_pos h] using copy_one ck dv gv (e h)
  · simp [callback,T.cb,scale,h]; exact gv

theorem Walk.keys (run : Walk a g v xs ys) : ys.keys = xs.keys := by
  induction run <;> simp [E.keys, *]

theorem Walk.sound {out} (ck : copiesOK c) (run : Walk a g v xs ys) (an : Links c f a out)
    (dv : v.data = true) (gv : Has c v [g]) (gg : g ∈ c.kid f 0)
    (sx : Row c xs a) (sub : ∀ i ∈ xs.keys, i ∈ List.range a.w) :
    Row c ys out ∧
    scale c a * μ c ys ≤ scale c a * (μ c xs + xs.keys.length) + xs.keys.length * μ c v := by
  induction run with
  | nil => exact ⟨by rfl,by simp [E.keys,μ]⟩
  | @next xs ys i t b fs _ ih =>
    obtain ⟨⟨_,hx⟩,hs⟩ := pair_ok.mp sx
    obtain ⟨hc,allow,link⟩ := an g gg i (sub i (.head _))
    obtain ⟨cb,cbm⟩ := callback_ok ck dv gv hc
    obtain ⟨gy,my⟩ := ih hs (fun k h => sub k (.tail _ h))
    refine ⟨pair_ok.mpr ⟨⟨allow,?_⟩,gy⟩,?_⟩
    · simp only [valid,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨link t (node_ok.mp hx).1.1,cb⟩,node_ok.mp (narrow hx)⟩
    · simp only [μ,E.keys,List.length_cons,Nat.mul_add,Nat.succ_mul xs.keys.length,
        Nat.mul_one] at my ⊢
      omega

theorem iterate (ck : copiesOK c) (run : Walk a g v xs ys) (an : IterOK c f a)
    (dv : v.data = true) (gv : Has c v [g]) (gg : g ∈ c.kid f 0)
    (ha : a.k = .arr) (af : fits c a xs) (ff : f.h.length ≤ c.d)
    (sx : Row c xs a) :
    Has c (.node (f.array a.w) 0 ys) (c.ret f a) ∧
    μ c (.node (f.array a.w) 0 ys) ≤ W c f.h.length + μ c v + W c a.h.length + μ c xs := by
  obtain ⟨nw,ks⟩ := af.2 ha
  obtain ⟨gy,my⟩ := run.sound ck an.2 dv gv gg sx (by rw [ks]; simp)
  have ty : fits c (f.array a.w) ys := ⟨ff, fun _ => ⟨nw,run.keys.trans ks⟩⟩
  refine ⟨node_ok.mpr ⟨⟨an.1,ty⟩,gy⟩,?_⟩
  rw [ks, List.length_range] at my
  have lo : 0 < scale c a := by unfold scale; split <;> omega
  have hi : a.w ≤ scale c a := by unfold scale; split <;> omega
  have m : μ c ys ≤ μ c xs + a.w + μ c v := by
    apply Nat.le_of_mul_le_mul_left _ lo
    rw [Nat.mul_add]
    exact Nat.le_trans my (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
  have := Wpos c a.h.length
  simp [μ,T.pad,T.array]
  omega

end Depth
