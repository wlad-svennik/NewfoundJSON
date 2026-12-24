import Model
namespace Depth
abbrev cp (c : C) (t : T) (j : Int) := (t,j) ∈ c.copies
abbrev copiesOK (c : C) :=
  ∀ a ∈ c.copies, a.1.h.length < c.d ∧
    ∀ i ∈ c.keys, c.allowed a.1 i = true →
      ∀ t ∈ c.kid a.1 i, cp c t a.2 ∧ t.up a.2 ∈ c.kid (a.1.up a.2) i

variable {c : C} {j : Int}

theorem factor {i : Nat} (h : i < c.d) :
    (c.n+1) * W c (i+1) ≤ W c i := by
  unfold W
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  unfold Duplication.weight
  rw [show c.d-i = c.d-(i+1)+1 by omega, Nat.pow_succ, Nat.mul_comm _ (2*c.n+1)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem cpAllowed {t : T} {i} (h : c.allowed t i = true) :
    c.allowed (t.up j) i = true := h

theorem allowed_mem {t : T} {i} (h : c.allowed t i = true) : i ∈ c.keys :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem copy_keys (x : E) (j) : (x.copy j).keys = x.keys := by
  induction x <;> simp [E.copy, E.keys, *]

def Sends (c : C) (j : Int) : Target → Target → Prop
  | .one p, .one q => ∀ t ∈ p, cp c t j ∧ t.up j ∈ q
  | .row t, .row s => cp c t j ∧ s = t.up j
  | _, _ => False

/-- This induction is on the arbitrary concrete value, not the graph of
    slots. Even a cycle in a certificate cannot justify a circular proof. -/
theorem deep (ck : copiesOK c) {x : E} (v : x.data = true)
    {src dst : Target} (g : Good c x src) (l : Sends c j src dst) :
    Good c (x.copy j) dst ∧ (c.n+1) * μ c (x.copy j) ≤ μ c x := by
  induction x generalizing src dst with
  | nil =>
    cases src <;> cases dst <;> simp [Good, valid, E.copy, μ, Sends] at *
  | pair i a r ia ir =>
    cases src with
    | one => simp [Good,valid] at g
    | row t =>
      cases dst with
      | one => exact False.elim l
      | row s =>
        obtain ⟨h,rfl⟩ := (l : cp c t j ∧ s = t.up j)
        obtain ⟨⟨key,ga⟩,gr⟩ := pair_ok.mp g
        obtain ⟨va,vr⟩ := Bool.and_eq_true_iff.mp v
        obtain ⟨ha,ma⟩ := ia va ga (dst := .one (c.kid (t.up j) i))
          ((ck (t,j) h).2 i (allowed_mem key) key)
        obtain ⟨hr,mr⟩ := ir vr gr (dst := .row (t.up j)) ⟨h,rfl⟩
        exact ⟨pair_ok.mpr ⟨⟨cpAllowed key,ha⟩,hr⟩, by
          simp only [E.copy, μ, Nat.mul_add]; omega⟩
  | node t b fs ih =>
    cases src with
    | row => simp [Good,valid] at g
    | one p =>
      cases dst with
      | row => exact False.elim l
      | one q =>
        obtain ⟨⟨hp,fit⟩,gf⟩ := node_ok.mp g
        obtain ⟨h,hq⟩ := (l : ∀ u ∈ p, cp c u j ∧ u.up j ∈ q) t hp
        have lt : t.h.length < c.d := (ck (t,j) h).1
        obtain ⟨hf,mf⟩ := ih v gf (dst := .row (t.up j)) ⟨h,rfl⟩
        have fit' : fits c (t.up j) (fs.copy j) := by
          refine ⟨by rw [T.up_len]; omega,fun ht => ?_⟩
          rw [copy_keys]
          exact fit.2 ht
        refine ⟨node_ok.mpr ⟨⟨hq,fit'⟩,hf⟩, ?_⟩
        simp only [E.copy, μ, T.up_len, Nat.mul_add (c.n+1)]
        rw [Nat.mul_left_comm (c.n+1)]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (factor lt)) mf
  | _ => simp [E.data] at v

theorem copy_one (ck : copiesOK c) {v t} (data : E.data v = true)
    (g : Has c v [t]) (l : cp c t j) :
    Has c (v.copy j) [t.up j] ∧ (c.n+1)*μ c (v.copy j) ≤ μ c v := by
  apply deep ck data g
  simp [Sends, l]

theorem narrow {p t b fs} (g : Has c (.node t b fs) p) :
    Has c (.node t b fs) [t] :=
  node_ok.mpr ⟨⟨by simp, (node_ok.mp g).1.2⟩,(node_ok.mp g).2⟩

theorem narrowTag {t q b fs} (g : Has c (.node t b fs) [q]) : t = q :=
  List.mem_singleton.mp (node_ok.mp g).1.1

theorem pickTag {p e} (v : E.data e = true) (g : Has c e p) :
    ∃ t ∈ p, Has c e [t] := by
  cases e <;> try simp [E.data] at v
  all_goals try exact ⟨_,(node_ok.mp g).1.1,narrow g⟩
  all_goals simp [Has,Good,valid] at g

theorem root_le {t : T} {b r} : c.n+1 + μ c r ≤ μ c (.node t b r) := by
  simp only [μ, Nat.add_le_add_iff_right]
  exact Nat.le_trans (Wpos c _) (Nat.le_mul_of_pos_left _ (by omega))

end Depth
