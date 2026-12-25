import Growth
namespace Carry
open Bridge
open Depth (bits bits_min bits_add bits_sub bits_mul bits_neg)
set_option exponentiation.threshold 3600

theorem int_bits {s : String} {a : Int} (h : s.toInt? = some a) :
    bits a ≤ 4*s.utf8ByteSize + 1 := by
  refine bits_min (by omega) (Nat.lt_of_lt_of_le (parseInt h) ?_)
  have b := Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) (digits s)
  rw [←Nat.pow_mul] at b
  exact Nat.le_trans b (Nat.pow_le_pow_right (by decide) (by have := digitLe s;omega))

theorem floatParse {s y} (h : Num.parse s = .ok y) :
    y.n.natAbs ≤ numCap ∧ y.d ≤ 2^1074 := by
  simp only [Num.parse,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  repeat' first | contradiction | exact range h | (cases h;exact ⟨Nat.zero_le _,Nat.pow_pos (by decide)⟩) | split at h

def limbs (q : Num.Q) : Nat := max (bits q.n) (bits (q.d : Int))

theorem floatBits {y : Num.Q} (h : y.n.natAbs ≤ numCap ∧ y.d ≤ 2^1074) :
    limbs y ≤ 3072 := by
  rw [limbs,Nat.max_le]
  exact ⟨bits_min (by decide) (Nat.lt_of_le_of_lt h.1 (by decide)),
    bits_min (by decide) (by rw [Int.natAbs_ofNat];exact Nat.lt_of_le_of_lt h.2 (by decide))⟩

/-- Both the ordinary and mixed-float paths in Num.calculate. -/
def operand (a : E) (round : Bool) : Except String Num.Q := do
  let x ← Num.number a
  if round && Num.isInt a then Num.binary x else return x

theorem operand_bits {a : E} {y round} (h : operand a round = .ok y) :
    limbs y ≤ 3072+4*intDigits a := by
  simp only [operand,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  rename_i v hv
  split at h
  · exact Nat.le_trans (floatBits (range h)) (by omega)
  cases h
  unfold Num.number at hv
  split at hv
  · exact Nat.le_trans (floatBits (floatParse hv)) (by omega)
  · rename_i s _
    cases he : s.toInt? <;> rw [he] at hv <;> try contradiction
    cases hv
    have := int_bits he
    have := byteLe s
    simp only [limbs,Nat.max_le,intDigits,Int.natCast_one]
    exact ⟨by omega, Nat.le_trans (bits_min (by decide) (by decide) : bits 1 ≤ 3072) (by omega)⟩
  · contradiction

/-- The cross products, numerators and denominators used by the native
    operations, including comparison before any mixed rounding. -/
def intermediate (x y : Num.Q) : List Int :=
  let l := x.n*y.d
  let r := y.n*x.d
  [x.n, -x.n, x.d, y.n, y.d, l, r, l+r, l-r, x.n*y.n,
    (x.d:Int)*y.d, -x.n*y.d, (x.d:Int)*y.n.natAbs]

theorem intermediate_bits {x y : Num.Q} {z : Int} (h : z ∈ intermediate x y) :
    bits z ≤ 2*(limbs x+limbs y) := by
  have a := bits_mul x.n y.d
  have b := bits_mul y.n x.d
  have := bits_add (x.n*y.d) (y.n*x.d)
  have := bits_sub (x.n*y.d) (y.n*x.d)
  have := bits_mul x.n y.n
  have := bits_mul x.d y.d
  have := bits_mul (-x.n) y.d
  have := bits_mul x.d y.n.natAbs
  have ab : bits (y.n.natAbs : Int) = bits y.n := by simp [bits]
  simp only [intermediate,List.mem_cons,List.not_mem_nil,or_false] at h
  simp only [limbs,bits_neg,ab] at *
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> try rw [bits_neg]
  all_goals omega
end Carry
