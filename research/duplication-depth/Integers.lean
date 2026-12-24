import Steps
/- All exact integer operations of NewfoundJSON. Measures include one
   magnitude bit for zero. Floats and truth values take a constant header. -/
namespace Depth

def bits (x : Int) : Nat := x.natAbs.log2 + 1

theorem bits_positive (x) : 0 < bits x := Nat.succ_pos _
theorem bits_fit (x) : Int.natAbs x < 2 ^ bits x := Nat.lt_log2_self
theorem bits_min {x : Int} {k : Nat} (p : 0 < k) (h : x.natAbs < 2^k) :
    bits x ≤ k := by
  unfold bits
  by_cases hx : x.natAbs = 0
  · rw [hx]
    rw [Nat.log2_zero]; exact p
  · exact (Nat.log2_lt hx).mpr h

theorem bits_mul (x y : Int) : bits (x*y) ≤ bits x + bits y := by
  apply bits_min (Nat.add_pos_left (bits_positive x) _)
  rw [Int.natAbs_mul, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (bits_fit x) (bits_fit y)

theorem joint (x y : Int) : x.natAbs + y.natAbs < 2 ^ (bits x + bits y) := by
  have a := bits_fit x
  have b := bits_fit y
  have px := bits_positive x
  have py := bits_positive y
  by_cases h : bits x ≤ bits y
  · have w := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have q := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show bits y + 1 ≤ bits x + bits y by omega)
    rw [Nat.pow_succ] at q
    omega
  · have w := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_ge h)
    have q := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show bits x + 1 ≤ bits x + bits y by omega)
    rw [Nat.pow_succ] at q
    omega

theorem bits_add (x y : Int) : bits (x+y) ≤ bits x + bits y :=
  bits_min (Nat.add_pos_left (bits_positive x) _)
    (Nat.lt_of_le_of_lt (Int.natAbs_add_le x y) (joint x y))
theorem bits_sub (x y : Int) : bits (x-y) ≤ bits x + bits y :=
  bits_min (Nat.add_pos_left (bits_positive x) _)
    (Nat.lt_of_le_of_lt (Int.natAbs_sub_le x y) (joint x y))
theorem bits_neg (x : Int) : bits (-x) = bits x := by simp [bits]

inductive Exact where | plus | minus | times
def Exact.run : Exact → Int → Int → Int
  | .plus => (· + ·)
  | .minus => (· - ·)
  | .times => (· * ·)

theorem integer_step (P i j h a b x y) (op : Exact) :
    Step P (.arith i j h (.node a (bits x) .nil) (.node b (bits y) .nil))
      (.node (numTag h a b) (bits (op.run x y)) .nil) := by
  apply Step.scalar
  apply Nat.le_trans (m := bits x + bits y) _ (by omega)
  cases op
  · exact bits_add x y
  · exact bits_sub x y
  · exact bits_mul x y

theorem negation_step (P i j h a b x) :
    Step P (.arith i j h (.node a (bits x) .nil) (.node b 0 .nil))
      (.node (numTag h a b) (bits (-x)) .nil) :=
  Step.scalar (by rw [bits_neg]; omega)
#print axioms integer_step
end Depth
