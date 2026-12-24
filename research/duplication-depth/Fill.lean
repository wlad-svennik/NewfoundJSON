import Copy
namespace Depth

/-- Remove a binding exactly once. If a source name has several uses they
    must have received distinct copies during distribution. -/
inductive Take : Nat → E → E → E → Prop where
  | here : Take i (.pair i v xs) v xs
  | skip : Take i xs v ys → Take i (.pair k z xs) v (.pair k z ys)

inductive Fill : E → E → E → E → Prop where
  | hole : Take i s v t → Fill s (.hole i) v t
  | nil : Fill s .nil .nil s
  | pair : Fill s a x u → Fill u b y t → Fill s (.pair i a b) (.pair i x y) t
  | node : Fill s fs gs t → Fill s (.node f b fs) (.node f b gs) t
  | app : Fill s a x u → Fill u b y t → Fill s (.app i j h a b) (.app i j h x y) t
  | invoke : Fill s a x u → Fill u b y t → Fill s (.invoke f g a b) (.invoke f g x y) t
  | arith : Fill s a x u → Fill u b y t → Fill s (.arith i j h a b) (.arith i j h x y) t

def Pool (c : C) (f : T) : E → Prop
  | .nil => True
  | .pair i a xs => Has c a (c.kid f i) ∧ Pool c f xs
  | _ => False

variable {c : C} {f : T}

theorem poolRow {s} (h : Row c s f) : Pool c f s := by
  induction s <;> simp [Pool, Row, Good, valid] at *
  case pair i a b ia ib => exact ⟨h.1.2, ib h.2⟩

theorem Take.pool {i s v t} (w : Take i s v t) (p : Pool c f s) :
    Has c v (c.kid f i) ∧ Pool c f t := by
  induction w with
  | here => exact p
  | skip _ ih =>
    simp only [Pool] at *
    exact ⟨(ih p.2).1,p.1,(ih p.2).2⟩

theorem Take.cost {i s v t} (w : Take i s v t) (c) :
    μ c s = μ c v + μ c t := by
  induction w <;> simp only [μ] at * <;> omega

theorem Take.data {i s v t} (w : Take i s v t) (p : s.data = true) :
    v.data = true ∧ t.data = true := by
  induction w with
  | here => exact Bool.and_eq_true_iff.mp p
  | skip _ ih =>
    simp only [E.data, Bool.and_eq_true] at *
    exact ⟨(ih p.2).1,p.1,(ih p.2).2⟩

theorem Take.row {i s v t} (w : Take i s v t) (p : Row c s f) :
    (c.allowed f i = true ∧ Has c v (c.kid f i)) ∧ Row c t f := by
  induction w with
  | here => exact pair_ok.mp p
  | skip _ ih =>
    obtain ⟨a,b⟩ := pair_ok.mp p
    exact ⟨(ih b).1, pair_ok.mpr ⟨a,(ih b).2⟩⟩

theorem Fill.cost {s a x t} (w : Fill s a x t) (c) :
    μ c x + μ c t = μ c a + μ c s := by
  induction w with
  | hole t => simpa [μ] using (t.cost c).symm
  | _ => simp only [μ] at * <;> omega

theorem Fill.rowKeys {s a x t} (w : Fill s a x t) {g z}
    (p : valid c g a (.row z) = true) : x.keys = a.keys := by
  induction w <;> simp only [valid, E.keys, Bool.and_eq_true] at * <;> try contradiction
  case pair ih ir => rw [ir p.2]

theorem Fill.typed {s a x t} (w : Fill s a x t) {z}
    (p : Pool c f s) (h : valid c (some f) a z = true) :
    Pool c f t ∧ Good c x z := by
  induction w generalizing z with
  | hole tk =>
    cases z with
    | row => simp [valid] at h
    | one =>
      simp only [valid,decide_eq_true_eq] at h
      exact ⟨(tk.pool p).2, widen (tk.pool p).1 h⟩
  | nil => cases z <;> exact ⟨p,h⟩
  | pair _ _ ia ib =>
    cases z with
    | one => simp [valid] at h
    | row =>
      obtain ⟨⟨hi,ha⟩,hb⟩ := pair_ok.mp h
      obtain ⟨p',a'⟩ := ia p ha
      obtain ⟨p'',b'⟩ := ib p' hb
      exact ⟨p'',pair_ok.mpr ⟨⟨hi,a'⟩,b'⟩⟩
  | node w ih =>
    cases z with
    | row => simp [valid] at h
    | one =>
      obtain ⟨⟨hp,fit⟩,g⟩ := node_ok.mp h
      obtain ⟨p',r⟩ := ih p g
      exact ⟨p',node_ok.mpr ⟨⟨hp,by unfold fits; rw [w.rowKeys g]; exact fit⟩,r⟩⟩
  | app _ _ ia ib | arith _ _ ia ib | invoke _ _ ia ib =>
    cases z with
    | row => simp [valid] at h
    | one =>
      simp only [valid, Bool.and_eq_true] at h
      obtain ⟨p',a'⟩ := ia p h.1.2
      obtain ⟨p'',b'⟩ := ib p' h.2
      exact ⟨p'',by simp only [Good, valid, Bool.and_eq_true]; exact ⟨⟨h.1.1,a'⟩,b'⟩⟩
end Depth
