import Mapping
namespace Depth

/-- Count free occurrences after lexical resolution, including uses in
    closures. Discarding an accumulator component requires no copies. -/
def Pat.affine : Pat → Bool
  | .bind uses => decide (uses.length ≤ 1)
  | .tuple _ ps => ps.affine
  | .endp => true
  | .next _ p ps => p.affine && ps.affine

def Pat.stepOK : Pat → Bool
  | .tuple 2 (.next 0 acc (.next 1 _ .endp)) => acc.affine
  | _ => false

abbrev FoldStart (P : Program) (c : C) (f g : T) :=
  g.k = K.lam ∧ (P g.site).pat.stepOK = true ∧
  f.reducer ∈ c.ret f g ∧ c.allowed f.reducer 0 = true ∧ g ∈ c.kid f.reducer 0

/-- The return port is an inductive invariant. It contains the seed and
    every step result. Only the step closure and the pair constructor are
    replicated across positions. In particular a helper that copies the
    accumulator must still discharge its ordinary copy obligations. -/
abbrev TurnOK (c : C) (f a g t : T) (i : Nat) :=
  (1 < t.w → cp c f (-(i:Int)-1) ∧ cp c g (-(i:Int)-1)) ∧
  c.allowed (t.args f i) 0 = true ∧ c.allowed (t.args f i) 1 = true ∧
  C.sub (c.ret f a) (c.kid (t.args f i) 0) ∧
  C.sub (c.kid t i) (c.kid (t.args f i) 1) ∧
  c.link (t.cb g i) (t.args f i) (c.ret f a)

abbrev FoldOK (c : C) (f a : T) :=
  C.sub (c.kid a 0) (c.ret f a) ∧
  ∀ g ∈ c.kid f 0, g.k = K.lam ∧
    ∀ t ∈ c.kid a 1, t.k = K.arr →
      t.w ≤ c.keys.length ∧ ∀ i ∈ List.range t.w, TurnOK c f a g t i

def turn (f t g : T) (v : E) (i : Nat) (acc x : E) :=
  E.invoke (t.cb g i) (t.args f i) (callback t i v)
    (.node (t.args f i) 0 (.pair 0 acc (.pair 1 x .nil)))

/-- A left fold is an application spine, with exactly one occurrence of
    the preceding result in the next pair. -/
inductive Chain (f t g : T) (v : E) : E → E → E → Prop where
  | nil : Chain f t g v .nil acc acc
  | next : Chain f t g v xs (turn f t g v i acc x) z →
      Chain f t g v (.pair i x xs) acc z

variable {c : C} {f a t g : T} {i : Nat} {v xs acc z : E}

theorem turnWeight (ck : copiesOK c) (ff : f.h.length ≤ c.d) (ok : TurnOK c f a g t i) :
    (t.args f i).h.length ≤ c.d ∧
    scale c t * W c (t.args f i).h.length ≤ W c f.h.length := by
  by_cases h : 1 < t.w
  · have b : f.h.length < c.d := (ck _ (ok.1 h).1).1
    simp only [T.args,T.array,T.cb,scale,if_pos h,T.up_len]
    exact ⟨b,factor b⟩
  · simpa only [T.args,T.array,T.cb,scale,if_neg h,Nat.one_mul] using
      And.intro ff (Nat.le_refl (W c f.h.length))

theorem Chain.sound (ck : copiesOK c) (run : Chain f t g v xs acc z)
    (ok : ∀ i ∈ List.range t.w, TurnOK c f a g t i)
    (ff : f.h.length ≤ c.d) (two : 2 ≤ c.n)
    (dv : v.data = true) (gv : Has c v [g]) (sx : Row c xs t)
    (sub : ∀ i ∈ xs.keys, i ∈ List.range t.w) (av : Has c acc (c.ret f a)) :
    Has c z (c.ret f a) ∧ scale c t * μ c z ≤
      scale c t * (μ c acc + μ c xs + xs.keys.length) +
      xs.keys.length * (W c f.h.length + μ c v) := by
  induction run with
  | nil => exact ⟨av,by simp [μ,E.keys]⟩
  | @next xs i acc x z _ ih =>
    have u := ok i (sub _ (.head _))
    obtain ⟨d,weight⟩ := turnWeight ck ff u
    obtain ⟨cp,k0,k1,back,item,link⟩ := u
    obtain ⟨cb,bound⟩ := callback_ok (a:=t) (i:=i) ck dv gv (fun h => (cp h).2)
    obtain ⟨⟨_,hx⟩,tail⟩ := pair_ok.mp sx
    have arg : Has c (.node (t.args f i) 0 (.pair 0 acc (.pair 1 x .nil))) [t.args f i] :=
      node_ok.mpr ⟨⟨.head _,⟨d,fun _ => ⟨two,rfl⟩⟩⟩,pair_ok.mpr
        ⟨⟨k0,widen av back⟩,pair_ok.mpr ⟨⟨k1,widen hx item⟩,rfl⟩⟩⟩
    have step : Has c (turn f t g v i acc x) (c.ret f a) :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true link,cb⟩,arg⟩
    obtain ⟨r,l⟩ := ih tail (fun j h => sub _ (.tail _ h)) step
    refine ⟨r,?_⟩
    simp only [turn,μ,show (t.args f i).pad = 0 by rfl,E.keys,List.length_cons,
      Nat.add_zero,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.succ_mul xs.keys.length] at l ⊢
    omega

theorem fold_sound (ck : copiesOK c) (run : Chain f t g v xs acc z)
    (ok : FoldOK c f a) (ff : f.h.length ≤ c.d) (two : 2 ≤ c.n)
    (dv : v.data = true) (gv : Has c v [g]) (gg : g ∈ c.kid f 0)
    (seed : Has c acc (c.kid a 0)) (mt : t ∈ c.kid a 1) (ht : t.k = .arr)
    (fit : fits c t xs) (sx : Row c xs t) :
    Has c z (c.ret f a) ∧ μ c z ≤
      μ c acc + μ c xs + W c t.h.length + W c f.h.length + μ c v := by
  obtain ⟨nw,ks⟩ := fit.2 ht
  obtain ⟨r,b⟩ := run.sound ck ((ok.2 _ gg).2 _ mt ht).2 ff two dv gv sx
    (by rw [ks];simp) (widen seed ok.1)
  rw [ks,List.length_range] at b
  have pos : 0 < scale c t := by unfold scale;split <;> omega
  have hi : t.w ≤ scale c t := by unfold scale;split <;> omega
  have w := Wpos c t.h.length
  have q := Nat.le_trans b (Nat.add_le_add_left
    (Nat.mul_le_mul_right (W c f.h.length + μ c v) hi) _)
  rw [← Nat.mul_add] at q
  exact ⟨r,Nat.le_trans (Nat.le_of_mul_le_mul_left q pos) (by omega)⟩

#print axioms fold_sound
end Depth
