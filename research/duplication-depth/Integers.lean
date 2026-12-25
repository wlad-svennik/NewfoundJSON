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

/-- Additive feedback can cost only one bit per operation, even when
    both operands depend on the previous accumulator. -/
theorem joint_max (x y : Int) :
    x.natAbs + y.natAbs < 2 ^ (max (bits x) (bits y) + 1) := by
  have a := Nat.lt_of_lt_of_le (bits_fit x)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left (bits x) (bits y)))
  have b := Nat.lt_of_lt_of_le (bits_fit y)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right (bits x) (bits y)))
  rw [Nat.pow_succ]
  omega

theorem bits_add_max (x y : Int) : bits (x+y) ≤ max (bits x) (bits y) + 1 :=
  bits_min (Nat.succ_pos _) (Nat.lt_of_le_of_lt (Int.natAbs_add_le x y) (joint_max x y))
theorem bits_sub_max (x y : Int) : bits (x-y) ≤ max (bits x) (bits y) + 1 :=
  bits_min (Nat.succ_pos _) (Nat.lt_of_le_of_lt (Int.natAbs_sub_le x y) (joint_max x y))

theorem joint (x y : Int) : x.natAbs + y.natAbs < 2 ^ (bits x + bits y) := by
  have := bits_positive x
  have := bits_positive y
  exact Nat.lt_of_lt_of_le (joint_max x y) (Nat.pow_le_pow_right (by decide) (by omega))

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
