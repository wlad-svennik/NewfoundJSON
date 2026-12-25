import Gate
import Widths
namespace Carry
open Bridge
theorem digitBound (e : E) : intDigits e ≤ content e := by
  unfold intDigits
  split
  · rw [content];exact Nat.le_trans (digitLe _) (Nat.le_add_left _ _)
  · exact Nat.zero_le _

def numberWidth (x : E) (b : Bool) : Nat :=
  match operand x b with
  | .error _ => 0
  | .ok q => limbs q

def bothWidths (x : E) := max (numberWidth x false) (numberWidth x true)
theorem decoded {x b q} (h : operand x b = .ok q) : limbs q ≤ bothWidths x := by
  cases b
  · exact Nat.le_trans (by simp [numberWidth,h] : limbs q ≤ numberWidth x false) (Nat.le_max_left _ _)
  · exact Nat.le_trans (by simp [numberWidth,h] : limbs q ≤ numberWidth x true) (Nat.le_max_right _ _)

theorem both_le (x) : bothWidths x ≤ 3072+4*content x := by
  have t (b) : numberWidth x b ≤ 3072+4*content x := by
    unfold numberWidth
    split
    · exact Nat.zero_le _
    rename_i h
    exact Nat.le_trans (operand_bits h) (by have := digitBound x;omega)
  exact Nat.max_le.mpr ⟨t _,t _⟩

/-- Account for a unary operand or for two operands and their cross products.
    Include both float conversion paths, even when only one is needed. -/
def scratch : E → Nat
  | .ap (.fn _) (.cell none x (.cell none y .nil)) => 2*(bothWidths x+bothWidths y)
  | .ap (.fn _) x => bothWidths x
  | _ => 0

theorem intermediates {x y b c u v z} (op : String)
    (a : operand x b = .ok u) (h : operand y c = .ok v) (mem : z ∈ intermediate u v) :
    Depth.bits z ≤ scratch (.ap (.fn op) (arr [x,y])) :=
  Nat.le_trans (intermediate_bits mem) (Nat.mul_le_mul_left 2 (Nat.add_le_add (decoded a) (decoded h)))

theorem scratch_bound (e) : scratch e ≤ 12288+8*bytes e := by
  unfold scratch
  split
  · rename_i _ x y
    have := both_le x;have := both_le y
    simp only [bytes,content];omega
  · rename_i _ x _
    have := both_le x
    simp only [bytes,content];omega
  · exact Nat.zero_le _

def bitCharge (u : E) := (1+bytes u+scratch u)^3
noncomputable def bitBound (n d) :=
  (calls n d+1)*(12289+9*byteBound n d)^3

theorem bit_bill {r n d} (m : Measured r n d) : bill bitCharge r ≤ bitBound n d := by
  let lim := (12289+9*byteBound n d)^3
  have sum (xs : List E) (h : ∀ u ∈ xs, bytes u ≤ byteBound n d) :
      (xs.map bitCharge).sum ≤ xs.length*lim := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (bitCharge x)]
      refine Nat.add_le_add (ih fun u g => h u (.tail _ g)) (Nat.pow_le_pow_left ?_ 3)
      have := scratch_bound x
      have := h x (.head _)
      omega
  refine Nat.le_trans (sum _ m.2.1) (Nat.mul_le_mul_right _ ?_)
  rw [List.length_append]
  exact Nat.add_le_add m.1 (by cases r <;> simp [results])

theorem native_bit_bill {ds x e d ev} (same : Aligned ds x e)
    (ok : Depth.check e d ev = true) :
    bill bitCharge (Clock.run ds x) ≤ bitBound (inputSize ds x e) d :=
  bit_bill (native_measured same ok (Nat.le_refl _))

theorem checked_bit_bill {keys src e d ev answer}
    (accept : runChecked keys src e d ev = some answer) :
    bill bitCharge (countedText src) ≤ bitBound (allowanceFor src.utf8ByteSize) d := by
  obtain ⟨_,_,_,_,_,_,_,_,m⟩ := checked_transfer accept
  exact bit_bill m

#print axioms intermediates
#print axioms native_bit_bill
#print axioms checked_bit_bill
end Carry
