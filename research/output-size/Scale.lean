/- Concrete bound on the decimal interval used by Bridge.Num.render.
   Work with powers of integers throughout, including the approximation
   of log10(2) used by the native implementation. -/
import Growth
namespace Wire.FP
open Bridge
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem unpow {a b n : Nat} (nz : n ≠ 0) (le : a^n ≤ b^n) : a ≤ b := by
  apply Classical.byContradiction; intro h
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_left (Nat.lt_of_not_le h) nz) le

theorem adjust {i j u v : Nat} (k : Int)
    (range : -1074 ≤ k ∧ k ≤ 3071)
    (a : (i:Int) - j = k+1)
    (b : k * 30103 / 100000 + 2 ≤ (v:Int) - u) :
    2^i * 10^u ≤ 2^j * 10^v := by
  by_cases h : j ≤ i
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.pow_add,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply unpow (by decide : 93 ≠ 0)
    rw [Nat.mul_pow,← Nat.pow_mul, Nat.mul_comm m, Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (by decide : 2^93 ≤ 10^28) m))
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
    rw [Nat.pow_add,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply unpow (by decide : 1000 ≠ 0)
    rw [Nat.mul_pow,← Nat.pow_mul 2, Nat.mul_comm m, Nat.pow_mul]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (by decide : 10^301 ≤ 2^1000) m))
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mantissa (a d : Nat) (hd : d ≠ 0) (e : Int)
    (k : Int) (hk : k = (a.log2:Int) - d.log2) (he : e ≤ k) :
    (a <<< (-e).toNat) / (d <<< e.toNat) < 2^((k-e).toNat+1) := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.div_lt_iff_lt_mul (Nat.mul_pos
      (Nat.pos_of_ne_zero hd) (Nat.pow_pos (by decide)))]
  refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n:=a))
    (Nat.pow_pos (by decide))) ?_
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.log2_self_le hd)))
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def upper (m unit den : Nat) := (4*m*unit+2*unit-m%2)/den

theorem hi_bound (a d : Nat) (k e q : Int) (hk : k = (a.log2:Int) - d.log2)
    (ran : -1074 ≤ k ∧ k ≤ 3071) (he : e ≤ k)
    (hq : k * 30103 / 100000 - 17 ≤ q) :
    upper ((a <<< (-e).toNat) / (d <<< e.toNat)) (10^(-q).toNat <<< e.toNat)
      ((4*10^q.toNat) <<< (-e).toNat) < 10^19 := by
  let m := (a <<< (-e).toNat) / (d <<< e.toNat)
  have hm : m < 2^((k-e).toNat+1) := by
    by_cases hd : d = 0
    · simp [m,hd,Nat.pow_pos]
    exact mantissa a d hd e k hk he
  let u : Nat := 10^(-q).toNat <<< e.toNat
  let den : Nat := (4*10^q.toNat) <<< (-e).toNat
  have hu : 0 < u := by unfold u; rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have dp : 0 < den := by
    unfold den; rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  change (4*m*u+2*u-m%2)/den < _
  apply (Nat.div_lt_iff_lt_mul dp).mpr
  refine Nat.lt_of_le_of_lt (Nat.sub_le _ _) ?_
  rw [← Nat.add_mul]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (show 4*m+2 < 4*2^((k-e).toNat+1) by omega) hu)
  have z := adjust (i:=(k-e).toNat+1+e.toNat) (j:=(-e).toNat)
    (u:=(-q).toNat) (v:=19+q.toNat) k ran (by omega) (by omega)
  rw [Nat.pow_add,Nat.pow_add 10] at z
  unfold den u
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = 4 * (2^((k-e).toNat+1) * 2^e.toNat * 10^(-q).toNat)))
    (Nat.le_trans (Nat.mul_le_mul_left 4 z) (Nat.le_of_eq (by ac_rfl)))

theorem logs {x y : Num.Q} (h : Num.binary x = .ok y) :
    -1074 ≤ (y.n.natAbs.log2:Int) - y.d.log2 ∧ (y.n.natAbs.log2:Int) - y.d.log2 ≤ 3071 := by
  obtain ⟨hn,hd⟩ := Carry.range h
  have a : y.n.natAbs.log2 < 3072 := by
    by_cases hz : y.n.natAbs = 0
    · rw [hz,Nat.log2_zero]; decide
    exact (Nat.log2_lt hz).mpr (Nat.lt_of_le_of_lt hn (by unfold Carry.numCap; decide))
  have d : y.d.log2 < 1075 := by
    by_cases hz : y.d = 0
    · rw [hz,Nat.log2_zero]; decide
    exact (Nat.log2_lt hz).mpr (Nat.lt_of_le_of_lt hd (by decide))
  omega
end Wire.FP
