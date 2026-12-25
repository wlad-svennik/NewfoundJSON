import Tree
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
theorem binWidth {o} (h : Bin o) : String.utf8ByteSize o ≤ 6 := by
  simp [Bin] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The smaller operand width paid by a product. This charge applies
    to the concrete strict dispatch, even if evaluation later fails. -/
def increment : E → Nat
  | .ap (.fn "*") (.cell none a (.cell none b .nil)) => min (intDigits a) (intDigits b)
  | _ => 0

noncomputable def factorLimit (K : Nat) := (floatLimit+10)*(K+1)
noncomputable def ceiling (K : Nat) := (factorLimit K + 2)*(K+1)*(K+1)

end Carry
