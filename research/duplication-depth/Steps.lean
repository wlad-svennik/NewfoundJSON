import Dispatch
namespace Depth

/-- Erased execution. There is no resource guard and no premise about
    certificates, inferred types or the amount of remaining potential.
    Both branch choices and both operand orders are covered. -/
inductive Step (P : Program) : E → E → Prop where
  | head : Step P a b → Step P (.pair i a r) (.pair i b r)
  | tail : Step P a b → Step P (.pair i l a) (.pair i l b)
  | fields : Step P a b → Step P (.node t x a) (.node t x b)
  | func : Step P a b → Step P (.app i j h a r) (.app i j h b r)
  | arg : Step P a b → Step P (.app i j h l a) (.app i j h l b)
  | left : Step P a b → Step P (.arith i j h a r) (.arith i j h b r)
  | right : Step P a b → Step P (.arith i j h l a) (.arith i j h l b)
  | dispatch : Call P f x fs a y ys z →
      Step P (.app i j h (.node f x fs) (.node a y ys)) z
  | mapped : Call P f x fs a y ys z →
      Step P (.invoke f a (.node f x fs) (.node a y ys)) z
  | input : Step P a b → Step P (.invoke f t r a) (.invoke f t r b)
  | testing : Step P a b → Step P (.screen t a r) (.screen t b r)
  | release : a.data = true → Step P (.screen t a r) r
  | scalar : z ≤ 1+x+y →
      Step P (.arith i j h (.node a x fs) (.node b y gs)) (.node (numTag h a b) z .nil)

variable {P : Program} {c : C} {u v : E}

theorem Step.layout (s : Step P u v) {t : T} (r : Row c u t) :
    v.keys = u.keys := by
  induction s <;> simp only [Row,Good,valid,Bool.and_eq_true,E.keys] at * <;> try contradiction
  case tail ih => rw [ih r.2]

theorem arith_cost (c : C) {x y z : Nat} {a b : T} {fs gs} (h : H) (zle : z ≤ 1+x+y) :
    μ c (.node (numTag h a b) z .nil) ≤ μ c (.node a x fs) + μ c (.node b y gs) := by
  let w := W c (max h.length (max a.h.length b.h.length))
  have lo : 1+z ≤ 1+a.pad+x + (1+b.pad+y) := by omega
  have bound := Nat.mul_le_mul_right w lo
  rw [Nat.add_mul (1+a.pad+x)] at bound
  have ha : w ≤ W c a.h.length := Wanti c (by omega)
  have hb : w ≤ W c b.h.length := Wanti c (by omega)
  have ma := Nat.mul_le_mul_left (1+a.pad+x) ha
  have mb := Nat.mul_le_mul_left (1+b.pad+y) hb
  simp only [μ,numTag,scalar_len,show ∀ i j, (scalar i j).pad = 0 from fun _ _ => rfl,Nat.add_zero]
  dsimp [w] at *
  omega

theorem Step.preserve (ck : Checks P c) (s : Step P u v) {z}
    (g : Good c u z) : Good c v z ∧ μ c v < μ c u := by
  induction s generalizing z with
  | head _ ih =>
    cases z with
    | one => simp [Good,valid] at g
    | row =>
      obtain ⟨⟨k,ga⟩,gr⟩ := pair_ok.mp g
      obtain ⟨gb,l⟩ := ih ga
      exact ⟨pair_ok.mpr ⟨⟨k,gb⟩,gr⟩,by simp only [μ]; omega⟩
  | tail _ ih =>
    cases z with
    | one => simp [Good,valid] at g
    | row =>
      obtain ⟨gl,ga⟩ := pair_ok.mp g
      obtain ⟨gb,l⟩ := ih ga
      exact ⟨pair_ok.mpr ⟨gl,gb⟩,by simp only [μ]; omega⟩
  | fields s ih =>
    cases z with
    | row => simp [Good,valid] at g
    | one =>
      obtain ⟨⟨k,fit⟩,ga⟩ := node_ok.mp g
      obtain ⟨gb,l⟩ := ih ga
      exact ⟨node_ok.mpr ⟨⟨k,by unfold fits; rw [s.layout ga]; exact fit⟩,gb⟩,by simp only [μ]; omega⟩
  | release =>
    cases z with
    | row => simp [Good,valid] at g
    | one =>
      simp only [Good,valid,Bool.and_eq_true] at g
      exact ⟨g.2,by simp only [μ];omega⟩
  | func _ ih | left _ ih | testing _ ih =>
    cases z with
    | row => simp [Good,valid] at g
    | one =>
      simp only [Good,valid,Bool.and_eq_true] at g ⊢
      obtain ⟨gb,l⟩ := ih g.1.2
      exact ⟨⟨⟨g.1.1,gb⟩,g.2⟩,by simp only [μ]; omega⟩
  | arg _ ih | right _ ih | input _ ih =>
    cases z with
    | row => simp [Good,valid] at g
    | one =>
      simp only [Good,valid,Bool.and_eq_true] at g ⊢
      obtain ⟨gb,l⟩ := ih g.2
      exact ⟨⟨g.1,gb⟩,by simp only [μ]; omega⟩
  | dispatch run =>
    cases z with
    | row => simp [Good,valid] at g
    | one =>
      simp only [Good,valid,Bool.and_eq_true,decide_eq_true_eq] at g
      obtain ⟨mem,sub⟩ := g.1.1 _ g.1.2.1.1 _ g.2.1.1
      obtain ⟨gz,l⟩ := run.sound ck mem (narrow (node_ok.mpr g.1.2)) (narrow (node_ok.mpr g.2))
      exact ⟨widen gz sub,by simp only [μ] at l ⊢; omega⟩
  | mapped run =>
    cases z with
    | row => simp [Good,valid] at g
    | one =>
      simp only [Good,valid,Bool.and_eq_true,decide_eq_true_eq] at g
      obtain ⟨gz,l⟩ := run.sound ck g.1.1.1 (node_ok.mpr g.1.2) (node_ok.mpr g.2)
      exact ⟨widen gz g.1.1.2,by simp only [μ] at l ⊢; omega⟩
  | @scalar bits x y i j h a fs b gs hz =>
    cases z with
    | row => simp [Good,valid] at g
    | one =>
      simp only [Good,valid,Bool.and_eq_true,decide_eq_true_eq] at g
      have lh := g.1.1.1
      have el := g.1.1.2 _ g.1.2.1.1 _ g.2.1.1
      have la := g.1.2.1.2.1
      have lb := g.2.1.2.1
      have lc := arith_cost (a:=a) (b:=b) (fs:=fs) (gs:=gs) c h hz
      refine ⟨node_ok.mpr ⟨⟨el.2,⟨?_, by simp [numTag,scalar]⟩⟩,rfl⟩,by simp only [μ] at lc ⊢; omega⟩
      simp only [numTag,scalar_len]
      omega

end Depth
