import Bounds
import FloatSize
namespace Wire
open Bridge
namespace Arith

def integer : S → Bool
  | .atom i _ => i
  | _ => false

theorem known {s a} (p : Fits s a) (i : integer s = true) : Num.isInt a = true := by
  cases s <;> try contradiction
  rw [Fits] at p
  exact p.2.1 i

def places (s : S) : B := .peak (.num 1) (width s)

theorem input_size {s a x} (p : Fits s a) (i : Num.isInt a = true)
    (e : Num.number a = .ok x) : x.d = 1 ∧ x.n.natAbs < 10^(places s).val := by
  obtain ⟨hd,hn⟩ := Carry.numberInt i e
  refine ⟨hd,Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) ?_)⟩
  have le := bounds p false false
  unfold Num.isInt at i; split at i <;> try contradiction
  rename_i t
  have dig : Carry.digits t ≤ t.utf8ByteSize := Carry.digitLe t
  change t.utf8ByteSize ≤ _ at le
  exact Nat.le_trans dig (Nat.le_trans le (Nat.le_max_right ..))

def resultShape (ints : Bool) (digits : B) : S :=
  let signed := B.plus digits (.num 1)
  .atom ints (if ints then signed else .peak signed (.num 26))

def binaryShape (op : String) (x y : S) : S :=
  if op = "/" then .atom false (.num 26)
  else if op = "+" ∨ op = "-" ∨ op = "*" then
    resultShape (integer x && integer y)
      (if op = "*" then .plus (places x) (places y)
       else .plus (.peak (places x) (places y)) (.num 1))
  else .atom false (.num 5)

def lit (v : Scalar) := E.lit v.1 v.2

theorem int_result {s : Scalar} {q : Num.Q} {b : B} (ints : Bool)
    (pos : 0 < b.val) (h : q.n.natAbs < 10^b.val)
    (r : Num.result true q = .ok s) : Fits (resultShape ints b) (lit s) := by
  cases r
  rw [resultShape,Fits]
  refine ⟨⟨_,_,rfl⟩,fun _ => rfl,?_⟩
  have l := Carry.printInt pos h
  have w := Carry.byteLe (toString q.n)
  change (toString q.n).utf8ByteSize ≤ _
  split <;> simp only [B.val] <;> omega

theorem real_result {s : Scalar} {q : Num.Q} {b : B} (le : 26 ≤ b.val)
    (r : Num.result false q = .ok s) : Fits (.atom false b) (lit s) := by
  unfold Num.result at r
  cases eq : Num.binary q <;> rw [eq] at r <;> try contradiction
  cases r; rw [Fits]
  exact ⟨⟨_,_,rfl⟩,by simp,Nat.le_trans (FP.rendered eq) le⟩

theorem unary {s a v} (p : Fits s a) (r : scalarEval "neg" a = .ok v) :
    Fits (resultShape (integer s) (places s)) (lit v) := by
  rw [scalarEval] at r
  cases e : Num.number a <;> rw [e] at r <;> try contradiction
  rename_i x
  cases ii : Num.isInt a <;> rw [ii] at r
  · have hi : integer s = false := by
      cases hh : integer s <;> first | rfl | exact absurd (known p hh) (by simp [ii])
    rw [hi]
    exact real_result (Nat.le_max_right ..) r
  · apply int_result _ _ _ r
    · exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)
    · simp only [Int.natAbs_neg]
      exact (input_size p ii e).2

theorem plus_size {x y a b : Nat} (hx : x < 10^a) (hy : y < 10^b) :
    x+y < 10^(max a b + 1) := by
  have u := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_max_left a b))
  have v := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (Nat.le_max_right a b))
  rw [Nat.pow_succ]; omega

theorem comparison {op ord v} (h : Num.cmp op ord = .ok v) :
    Fits (.atom false (.num 5)) (lit v) := by
  have truth (b : Bool) : Fits (.atom false (.num 5)) (lit (scalarBool b)) := by
    rw [Fits]
    exact ⟨⟨_,_,rfl⟩,by simp,by cases b <;> decide⟩
  unfold Num.cmp at h; split at h <;> try contradiction
  all_goals cases h;exact truth _

theorem cmp_shape {op ord v} {s t : S} (h : Num.cmp op ord = .ok v) :
    Fits (binaryShape op s t) (lit v) := by
  have hi : Fits (.atom false (.num 5)) (lit v) := comparison h
  unfold Num.cmp at h; split at h <;> try contradiction
  all_goals exact hi

set_option maxHeartbeats 1200000
theorem calc_ok {s t a c op v} (p : Fits s a) (q : Fits t c)
    (r : Num.calculate op a c = .ok v) : Fits (binaryShape op s t) (lit v) := by
  simp only [Num.calculate,bind,Except.bind,pure,Except.pure] at r
  split at r
  · rename_i l m _
    cases e : Num.cmp op (compare l m) <;> rw [e] at r <;> try contradiction
    cases r;exact cmp_shape e
  cases ea : Num.number a <;> rw [ea] at r <;> try contradiction
  cases ec : Num.number c <;> simp only [ec] at r <;> try contradiction
  rename_i u w
  split at r
  · cases e : Num.cmp op (compare (u.n*w.d) (w.n*u.d)) <;> rw [e] at r <;> try contradiction
    cases r;exact cmp_shape e
  rename_i ops
  simp [List.contains_iff_mem] at ops
  by_cases ii : (Num.isInt a && Num.isInt c) = true
  · obtain ⟨du,hu⟩ := input_size p (Bool.and_eq_true_iff.mp ii).1 ea
    obtain ⟨dw,hw⟩ := input_size q (Bool.and_eq_true_iff.mp ii).2 ec
    have h := plus_size hu hw
    have ps : 0 < (places s).val := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)
    simp only [ii,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false,du,dw,Int.natCast_one,
      Int.mul_one] at r
    split at r
    · exact int_result _ (Nat.succ_pos _) (Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _) h) r
    · exact int_result _ (Nat.succ_pos _) (Nat.lt_of_le_of_lt (Int.natAbs_sub_le _ _) h) r
    · refine int_result _ (Nat.lt_of_lt_of_le ps (Nat.le_add_right ..)) ?_ r
      simp only [if_true,B.val];rw [Int.natAbs_mul,Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hu hw
    · rename_i ne₁ ne₂ ne₃
      have div : op = "/" := by
        apply ops <;> assumption
      subst op
      split at r <;> first | contradiction | exact real_result (Nat.le_refl 26) r
  · have notInts : (integer s && integer t) = false := by
      apply Bool.eq_false_iff.mpr; intro h
      exact ii (Bool.and_eq_true_iff.mpr ⟨known p (Bool.and_eq_true_iff.mp h).1,
        known q (Bool.and_eq_true_iff.mp h).2⟩)
    have real {z : Num.Q} (hr : Num.result false z = .ok v) :
        Fits (binaryShape op s t) (lit v) := by
      unfold binaryShape
      split
      · exact real_result (Nat.le_refl 26) hr
      · rw [if_pos (by
        rename_i h
        by_cases a : op = "+"
        · exact .inl a
        by_cases b : op = "-"
        · exact .inr (.inl b)
        exact .inr (.inr (Classical.byContradiction (fun ne => h (ops a b ne))))),notInts]
        exact real_result (Nat.le_max_right ..) hr
    simp only [Bool.eq_false_iff.mpr ii] at r
    repeat' first | exact real r | contradiction | split at r

end Arith
end Wire
