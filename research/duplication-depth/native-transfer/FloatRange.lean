import Decimal
set_option exponentiation.threshold 3200
namespace Carry
open Bridge
def numCap := (2^2099+1)*2^971

theorem quotient (a d : Nat) (e : Int) (lo : -1074 ≤ e)
    (k : (a.log2 : Int) - d.log2 ≤ 1024) :
    (a <<< (-e).toNat) / (d <<< e.toNat) ≤ 2^2099 := by
  by_cases nz : d = 0
  · simp [nz]
  have ha : a ≤ d * 2^1025 := by
    have l : a.log2+1 ≤ d.log2+1025 := by omega
    have b := Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n:=a)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) l)
    rw [Nat.pow_add] at b
    exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.log2_self_le nz))
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  apply Nat.div_le_of_le_mul
  have h := Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : (-e).toNat ≤ 1074))
  rw [Nat.mul_assoc,← Nat.pow_add] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))

theorem rounded (a d : Nat) (e : Int) (lo : -1074 ≤ e) (hi : e ≤ 971)
    (k : (a.log2 : Int)-d.log2 ≤ 1024) :
    Num.roundEven (a <<< (-e).toNat) (d <<< e.toNat) <<< e.toNat ≤ numCap := by
  rw [Nat.shiftLeft_eq]
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by decide) (by omega))
  have h := quotient a d e lo k
  simp only [Num.roundEven];split
  · exact Nat.succ_le_succ h
  · exact Nat.le_succ_of_le h

theorem range {x y : Num.Q} (ok : Num.binary x = .ok y) :
    y.n.natAbs ≤ numCap ∧ y.d ≤ 2^1074 := by
  simp only [Num.binary,bind,pure,Except.bind,Except.pure] at ok
  split at ok
  · cases ok
    exact ⟨Nat.zero_le _,Nat.pow_pos (by decide)⟩
  split at ok
  · contradiction
  rename_i h
  have aux : ∀ e : Int, -1074 ≤ e →
      ∀ m, m = Num.roundEven (x.n.natAbs <<< (-e).toNat) (x.d <<< e.toNat) →
      (if (decide (e > 971) || e == 971 && decide (m ≥ 2^53)) = true then
           (Except.error "number out of range" : Except String Num.Q)
        else .ok ⟨if x.n < 0 then -(↑(m <<< e.toNat) : Int) else ↑(m <<< e.toNat),
             1 <<< (-e).toNat,m == 0 && decide (x.n < 0)⟩) = .ok y →
      y.n.natAbs ≤ numCap ∧ y.d ≤ 2^1074 := by
    intro e lo m eq v
    split at v
    · contradiction
    rename_i ne
    have hi : e ≤ 971 := by
      by_cases bad : e ≤ 971
      · exact bad
      have b : e > 971 := by omega
      simp [b] at ne
    cases v
    subst m
    constructor
    · dsimp only;split <;> simp only [Int.natAbs_neg,Int.natAbs_ofNat] <;>
        exact rounded _ _ _ lo hi (by omega)
    · dsimp only;rw [Nat.shiftLeft_eq,Nat.one_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  exact aux _ (Int.le_max_left _ _) _ rfl ok

private theorem finiteMax (p : Nat → Nat) (n : Nat) : ∃ b, ∀ i ≤ n, p i ≤ b := by
  induction n with
  | zero => exact ⟨p 0,by simp⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (p (n+1)),fun i l => ?_⟩
    by_cases e : i = n+1
    · subst i;omega
    · have := h i (by omega);omega

/-- Any total formatter is bounded on the finite image of binary. -/
theorem finiteBinary (f : Num.Q → Nat) :
    ∃ b, ∀ x y, Num.binary x = .ok y → f y ≤ b := by
  let g (i d : Nat) := f ⟨i,d,true⟩ + f ⟨i,d,false⟩ +
    f ⟨-(i:Int),d,true⟩ + f ⟨-(i:Int),d,false⟩
  have h : ∀ i, ∃ b, ∀ d ≤ 2^1074, g i d ≤ b := fun i => finiteMax (g i) _
  obtain ⟨b,hb⟩ := finiteMax (fun i => (h i).choose) numCap
  refine ⟨b, fun x y ok => ?_⟩
  obtain ⟨a,d⟩ := range ok
  have t := Nat.le_trans ((h y.n.natAbs).choose_spec y.d d) (hb y.n.natAbs a)
  apply Nat.le_trans _ t
  obtain ⟨n,den,z⟩ := y
  have sign : (n.natAbs : Int) = n ∨ -(n.natAbs : Int) = n := by omega
  unfold g
  cases z <;> dsimp only <;> rcases sign with eq|eq <;> rw [eq] <;> omega

noncomputable def floatLimit : Nat :=
  (finiteBinary fun q => (Num.render q).utf8ByteSize).choose

theorem floatSmall {x y} (h : Num.binary x = .ok y) :
    (Num.render y).utf8ByteSize ≤ floatLimit :=
  (finiteBinary fun q => (Num.render q).utf8ByteSize).choose_spec _ _ h
end Carry
