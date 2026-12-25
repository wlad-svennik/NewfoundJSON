/- Natural polynomials bound the weight of a family of cost expressions.
   Adjacent tower heights eventually separate every such polynomial. -/
import Ranks
namespace Hierarchy

inductive Poly : (Nat → Nat) → Prop where
  | const (a : Nat) : Poly (fun _ => a)
  | input : Poly (fun n => n)
  | add {a b} : Poly a → Poly b → Poly (fun n => a n + b n)
  | mul {a b} : Poly a → Poly b → Poly (fun n => a n * b n)

theorem Poly.sub {p q} (a : Poly p) (b : Poly q) : Poly (fun n => p (q n)) := by
  induction a with
  | const x => exact .const x
  | input => exact b
  | add _ _ i j => exact .add i j
  | mul _ _ i j => exact .mul i j

theorem Poly.mono {p} (a : Poly p) {x y} (l : x ≤ y) : p x ≤ p y := by
  induction a with
  | const => exact Nat.le_refl _
  | input => exact l
  | add _ _ i j => exact Nat.add_le_add i j
  | mul _ _ i j => exact Nat.mul_le_mul i j

theorem Poly.exp {p} (a : Poly p) : ∃ d, ∀ k : Nat, p (2^k) ≤ 2^(d*(k+1)) := by
  induction a with
  | const x =>
    exact ⟨x,fun k => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right x (by omega)))⟩
  | input =>
    refine ⟨1,fun k => Nat.pow_le_pow_right (by decide) ?_⟩
    rw [Nat.one_mul]; omega
  | add _ _ i j =>
    obtain ⟨d,a⟩ := i; obtain ⟨e,b⟩ := j
    refine ⟨d+e+1, fun k => ?_⟩
    have x := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right (k+1) (Nat.le_add_right d e))
    have y := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right (k+1) (Nat.le_add_left e d))
    have u := Nat.add_le_add (Nat.le_trans (a k) x) (Nat.le_trans (b k) y)
    apply Nat.le_trans u
    rw [← Nat.mul_two,← Nat.pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.succ_mul]; omega
  | mul _ _ i j =>
    obtain ⟨d,a⟩ := i; obtain ⟨e,b⟩ := j
    refine ⟨d+e,fun k => ?_⟩
    rw [Nat.add_mul,Nat.pow_add]; exact Nat.mul_le_mul (a k) (b k)

theorem exp_lt {a b : Nat} (l : a < b) : 2^a < 2^b := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ b from l)
  rw [Nat.pow_succ] at this
  have := Nat.pow_pos (n:=a) (by decide : 0 < 2)
  omega

theorem Poly.diagonal {p} (a : Poly p) : ∃ n, p n < 2^n := by
  obtain ⟨d,h⟩ := a.exp
  let k := d+2+(d+2)
  refine ⟨2^k,Nat.lt_of_le_of_lt (h k) (exp_lt ?_)⟩
  have r : d+2 ≤ 2^(d+1) := Nat.lt_two_pow_self
  have u := Nat.mul_le_mul r r
  unfold k
  rw [Nat.pow_add,show d+2 = (d+1)+1 from rfl,Nat.pow_succ]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_comm 2 (2^(d+1)),Nat.mul_left_comm 2] at u ⊢
  rw [← Nat.mul_assoc (2^(d+1)) (2^(d+1))]
  omega

theorem tower_strict {a b} (l : a < b) (i) : tower i a < tower i b := by
  induction i with
  | zero => exact l
  | succ i ih => exact exp_lt ih

theorem eventually_separates {p} (a : Poly p) (i : Nat) :
    ∃ N, ∀ n ≥ N, tower i (p n) < tower (i+1) n := by
  obtain ⟨d,h⟩ := a.exp
  obtain ⟨j,b⟩ := (Poly.mul (.const d) (.add .input (.const 2))).diagonal
  have lin : ∀ k ≥ j, d * (k+2) < 2^k := by
    intro k l
    induction l with
    | refl => exact b
    | @step k _ ih =>
      have u : d ≤ d*(k+2) := Nat.le_mul_of_pos_right _ (by omega)
      rw [show k+1+2 = (k+2)+1 by omega,Nat.mul_succ,Nat.pow_succ]
      omega
  refine ⟨2^j,?_⟩
  intro n l
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) l
  have low := Nat.log2_self_le (Nat.ne_of_gt pos)
  have high := Nat.lt_log2_self (n:=n)
  have m : j ≤ n.log2 := by
    apply Nat.le_of_not_gt
    intro c
    have t := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n.log2+1 ≤ j by omega)
    omega
  rw [← tower_shift]
  exact tower_strict (Nat.lt_of_le_of_lt (a.mono (Nat.le_of_lt high))
    (Nat.lt_of_le_of_lt (h (n.log2+1)) (exp_lt (Nat.lt_of_lt_of_le (lin _ m) low)))) _

theorem separates {p} (a : Poly p) (i : Nat) : ∃ n, tower i (p n) < tower (i+1) n := by
  obtain ⟨n,h⟩ := eventually_separates a i
  exact ⟨n,h n (Nat.le_refl _)⟩

abbrev F (X : Type) (i : Nat) := Nat → X → D i

def Paid (h : Nat) {X} (c : Ctx X) (i : Nat) (f : F X i) : Prop :=
  ∃ p, Poly p ∧ ∀ n, B h c i (f n) (p n)

variable {X : Type} {c : Ctx X} {i h : Nat} {a b : F X i}
theorem Paid.add (u : Paid h c i a) (v : Paid h c i b) :
    Paid h c i (fun n x => plus i (a n x) (b n x)) := by
  obtain ⟨_,p,r⟩ := u; obtain ⟨_,q,s⟩ := v
  exact ⟨_,.add (.add p q) (.const 1),fun n => .add (r n) (s n)⟩

theorem Paid.lit {p} (v : Poly p) (i) (l : i ≤ h) :
    Paid h c i (fun n _ => K i (p n)) :=
  ⟨_,.add (.add v (.const 1)) (.const 1),fun n => .lift l (.lit (p n))⟩

theorem Paid.var {f} (v : c i f) : Paid h c i (fun _ => f) :=
  ⟨_,.const 1,fun _ => .var v⟩

theorem Paid.wk (u : Paid h c i a) (j) :
    Paid h (More c j) i (fun n x => a n x.1) := by
  obtain ⟨_,p,r⟩ := u
  exact ⟨_,p,fun n => (r n).wk j⟩

theorem Paid.lam {f : F (X × D i) i} (l : i+1 ≤ h)
    (u : Paid h (More c i) i f) :
    Paid h c (i+1) (fun n x y => f n (x,y)) := by
  obtain ⟨_,p,r⟩ := u
  exact ⟨_,.add p (.const 1),fun n => .lam l (r n)⟩

theorem Paid.ap {f : F X (i+1)} (u : Paid h c (i+1) f) (v : Paid h c i a)
    (l : i+1 ≤ h) :
    Paid h c i (fun n x => f n x (a n x)) := by
  obtain ⟨_,p,r⟩ := u; obtain ⟨_,q,s⟩ := v
  exact ⟨_,.mul (.add p (.const 1)) (.add q (.const 1)),
    fun n => (.le (.ap l (r n) (s n)) (wt_le ..))⟩

theorem Paid.q (u : Paid h c i a) (l : i ≤ h) :
    Paid h c 0 (fun n x => read i (a n x)) := by
  induction i with
  | zero => exact u
  | succ i ih =>
    exact ih (u.ap (.lit (.const 0) i (by omega)) l) (by omega)

theorem Paid.up {a : F X 0} (u : Paid h c 0 a) (l : i ≤ h) :
    Paid h c i (fun n x => K i (a n x)) := by
  obtain ⟨_,p,r⟩ := u
  exact ⟨_,.add p (.const 1),fun n => .lift l (r n)⟩

theorem Paid.closed {a : F Unit i} (u : Paid (h+1) empty i a) (l : i ≤ h+1) :
    ∃ p, Poly p ∧ ∀ n, read i (a n ()) ≤ tower h (p n) := by
  obtain ⟨_,p,r⟩ := u.q l
  exact ⟨_,p,fun n => (r n).bound⟩
end Hierarchy
