import FloatRange
namespace Carry
open Bridge

def intDigits : E → Nat
  | .lit "int" s => digits s
  | _ => 0

def Small (b : Nat) (r : Scalar) : Prop :=
  r.1.utf8ByteSize ≤ 5 ∧ digits r.2 ≤ b

theorem boolean {b : Nat} (l : 5 ≤ b) (t : Bool) : Small b (scalarBool t) := by
  cases t
  · exact ⟨by decide,l⟩
  · exact ⟨by decide,Nat.le_trans (by decide : 4 ≤ 5) l⟩

theorem smallCmp {b op ord v} (l : 5 ≤ b) (r : Num.cmp op ord = .ok v) : Small b v := by
  unfold Num.cmp at r;split at r <;> try contradiction
  all_goals cases r;exact boolean l _

theorem smallFloat {b x v} (l : floatLimit+5 ≤ b)
    (r : Num.result false x = .ok v) : Small b v := by
  unfold Num.result at r
  cases e : Num.binary x with
  | error => rw [e] at r;contradiction
  | ok y =>
    rw [e] at r;cases r
    exact ⟨by change 5 ≤ 5;omega,Nat.le_trans (digitLe _) (Nat.le_trans (floatSmall e) (by omega))⟩

theorem numberInt {x v} (i : Num.isInt x = true) (h : Num.number x = .ok v) :
    v.d = 1 ∧ v.n.natAbs < 10^intDigits x := by
  unfold Num.isInt at i;split at i <;> try contradiction
  rename_i s
  rw [Num.number] at h
  cases e : s.toInt? <;> rw [e] at h <;> try contradiction
  cases h
  exact ⟨rfl,parseInt e⟩

/-- A sum or difference needs at most one more decimal digit than
    its wider operand. Only a product needs the sum of the widths. -/
theorem joint10 {i j x y : Nat} (hx : x < 10^i) (hy : y < 10^j) :
    x+y < 10^(max i j+1) := by
  have l := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_max_left i j)
  have r := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_max_right i j)
  rw [Nat.pow_succ]
  omega

theorem integerOut {b : Nat} {q : Num.Q} {s} (p : 5 ≤ b)
    (h : q.n.natAbs < 10^b) (g : Num.result true q = .ok s) : Small b s := by
  cases g;exact ⟨by change 3 ≤ 5;omega,printInt (by omega : 0 < b) h⟩

def maths (op : String) := op = "+" ∨ op = "-" ∨ op = "*" ∨ op = "/"
theorem arithmetic {b x y : Nat} {a c v op} (bp : floatLimit+5 ≤ b)
    (ha : intDigits a ≤ x) (hc : intDigits c ≤ y)
    (add : maths op → max x y + 1 ≤ b ∧ (op = "*" → x+y ≤ b))
    (r : Num.calculate op a c = .ok v) : Small b v := by
  simp only [Num.calculate,bind,Except.bind,pure,Except.pure] at r
  split at r
  · rename_i s t _
    cases e : Num.cmp op (compare s t) <;> rw [e] at r <;> try contradiction
    cases r;exact smallCmp (by omega) e
  cases ea : Num.number a <;> rw [ea] at r <;> try contradiction
  cases ec : Num.number c <;> simp only [ec] at r <;> try contradiction
  rename_i u w
  split at r
  · cases e : Num.cmp op (compare (u.n*w.d) (w.n*u.d)) <;> rw [e] at r <;> try contradiction
    cases r;exact smallCmp (by omega) e
  rename_i ops
  have sum := add (by
    simp [List.contains_iff_mem] at ops
    by_cases h : op = "+";exact .inl h
    by_cases i : op = "-";exact .inr (.inl i)
    by_cases j : op = "*";exact .inr (.inr (.inl j))
    exact .inr (.inr (.inr (ops h i j))))
  by_cases ii : (Num.isInt a && Num.isInt c) = true
  · obtain ⟨du,bu⟩ := numberInt (Bool.and_eq_true_iff.mp ii).1 ea
    obtain ⟨dw,bw⟩ := numberInt (Bool.and_eq_true_iff.mp ii).2 ec
    have hu := Nat.lt_of_lt_of_le bu (Nat.pow_le_pow_right (by decide) ha)
    have hw := Nat.lt_of_lt_of_le bw (Nat.pow_le_pow_right (by decide) hc)
    have limb := Nat.pow_le_pow_right (by decide : 0 < 10) sum.1
    have h := Nat.lt_of_lt_of_le (joint10 hu hw) limb
    simp only [ii,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false,du,dw,Int.natCast_one,
      Int.mul_one] at r
    split at r
    · exact integerOut (by omega) (Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _) h) r
    · exact integerOut (by omega) (Nat.lt_of_le_of_lt (Int.natAbs_sub_le _ _) h) r
    · refine integerOut (by omega) ?_ r
      have limb := Nat.pow_le_pow_right (by decide : 0 < 10) (sum.2 rfl)
      dsimp only;rw [Int.natAbs_mul];rw [Nat.pow_add] at limb
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hu hw) limb
    · split at r <;> first | contradiction | exact smallFloat bp r
  · simp only [Bool.eq_false_iff.mpr ii] at r
    repeat' first | exact smallFloat bp r | contradiction | split at r

def Supports (op : String) (a : E) (b : Nat) :=
  (op = "neg" → intDigits a ≤ b) ∧
  (∀ x y, a = arr [x,y] → maths op →
    ∃ i j, intDigits x ≤ i ∧ intDigits y ≤ j ∧ max i j + 1 ≤ b ∧ (op = "*" → i+j ≤ b))
theorem scalarBound {op a b v} (l : floatLimit+5 ≤ b) (p : Supports op a b)
    (h : scalarEval op a = .ok v) : Small b v := by
  unfold scalarEval at h
  split at h
  · cases h;exact boolean (by omega) _
  · skip
    cases e : Num.number a <;> rw [e] at h <;> try contradiction
    rename_i u
    by_cases g : Num.isInt a = true
    · rw [g] at h
      refine integerOut (by omega) ?_ h
      simp only [Int.natAbs_neg]
      exact Nat.lt_of_lt_of_le (numberInt g e).2 (Nat.pow_le_pow_right (by decide) (p.1 rfl))
    · rw [Bool.eq_false_iff.mpr g] at h; exact smallFloat l h
  · cases h;exact boolean (by omega) _
  · cases h;exact boolean (by omega) _
  · rename_i x y _ _ _ _
    by_cases m : maths op
    · obtain ⟨_,_,hx,hy,le⟩ := p.2 _ _ rfl m
      exact arithmetic l hx hy (fun _ => le) h
    · exact arithmetic l (Nat.le_refl _) (Nat.le_refl _)
        (fun a => False.elim (m a)) h
  · contradiction
end Carry
