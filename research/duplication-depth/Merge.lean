import Mapping
namespace Depth

/-- Merging may discard or move entries in either order. For a nested
    collision the two inputs are removed before installing the combined
    value. Repeated keys can therefore be processed sequentially. -/
inductive Blend : E → E → E → Prop where
  | done : Blend l .nil l
  | dropL : Take i l v ls → Blend ls r out → Blend l r out
  | dropR : Take i r v rs → Blend l rs out → Blend l r out
  | move : Take i r v rs → Blend (.pair i v l) rs out → Blend l r out
  | reorder : Take i l v ls → Blend (.pair i v ls) r out → Blend l r out
  | nested : Take i l (.node a x fs) ls → Take i r (.node b y gs) rs →
      a.k = K.obj → b.k = K.obj → Blend fs gs both →
      Blend (.pair i (.node a x both) ls) rs out → Blend l r out

abbrev mergesOK (c : C) :=
  ∀ p ∈ c.merges, ∀ i ∈ c.keys,
    C.sub (c.kid p.2 i) (c.kid p.1 i) ∧
    ∀ x ∈ c.kid p.1 i, ∀ y ∈ c.kid p.2 i,
      x.k = K.obj → y.k = K.obj → (x,y) ∈ c.merges

abbrev mergeCall (c : C) (f a : T) :=
  ∀ x ∈ c.kid a 0, ∀ y ∈ c.kid a 1, x.k = K.obj → y.k = K.obj →
    (x,y) ∈ c.merges ∧ x ∈ c.ret f a

variable {c : C} {x y : T}
theorem objAllowed (h : x.k = .obj) {i} (k : i ∈ c.keys) : c.allowed x i = true := by
  simp [C.allowed, h, k]

theorem Blend.sound {l r o} (ck : mergesOK c) (run : Blend l r o)
    (hx : x.k = .obj) (hy : y.k = .obj) (xy : (x,y) ∈ c.merges)
    (gl : Row c l x) (gr : Row c r y) : Row c o x ∧ μ c o ≤ μ c l + μ c r := by
  induction run generalizing x y with
  | done => exact ⟨gl,by simp [μ]⟩
  | dropL tk _ ih =>
    obtain ⟨g,m⟩ := ih hx hy xy (tk.row gl).2 gr
    exact ⟨g,by rw [tk.cost]; omega⟩
  | dropR tk _ ih =>
    obtain ⟨g,m⟩ := ih hx hy xy gl (tk.row gr).2
    exact ⟨g,by rw [tk.cost]; omega⟩
  | move tk _ ih =>
    obtain ⟨⟨ki,gv⟩,gt⟩ := tk.row gr
    have k := allowed_mem ki
    have sub := (ck (x,y) xy _ k).1
    obtain ⟨g,m⟩ := ih hx hy xy (pair_ok.mpr ⟨⟨objAllowed hx k,widen gv sub⟩,gl⟩) gt
    exact ⟨g,by rw [tk.cost]; simp only [μ] at m; omega⟩
  | reorder tk _ ih =>
    obtain ⟨g,m⟩ := ih hx hy xy (pair_ok.mpr (tk.row gl)) gr
    exact ⟨g,by rw [tk.cost]; exact m⟩
  | nested tl tr ha hb _ _ ih ik =>
    obtain ⟨⟨ka,va⟩,la⟩ := tl.row gl
    obtain ⟨⟨_,vb⟩,rb⟩ := tr.row gr
    obtain ⟨⟨ia,fa⟩,ga⟩ := node_ok.mp va
    obtain ⟨⟨ib,_⟩,gb⟩ := node_ok.mp vb
    have sub := (ck (x,y) xy _ (allowed_mem ka)).2 _ ia _ ib ha hb
    obtain ⟨go,mo⟩ := ih ha hb sub ga gb
    obtain ⟨g,m⟩ := ik hx hy xy (pair_ok.mpr ⟨⟨ka,node_ok.mpr
      ⟨⟨ia,⟨fa.1, by simp [ha]⟩⟩,go⟩⟩,la⟩) rb
    refine ⟨g,?_⟩
    rw [tl.cost, tr.cost]
    simp only [μ] at m ⊢
    omega

end Depth
