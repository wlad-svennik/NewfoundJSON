import DepthBoundary

namespace Carry.Minimum
open Gen Gen.Incremental Depth

variable {m b d i j : Nat} {s u w : DB} {e : Source}

theorem resize {t : T} (h : small m d t) (l : t.h.length ≤ b) : small m b t := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1,l⟩,h.2⟩

theorem restrict {r} (h : legal m d r) (l : Short b r) : legal m b r := by
  obtain ⟨x,y,z,j⟩ := tags h
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨resize x l.1,resize y l.2.1⟩,resize z l.2.2⟩,j⟩

theorem weaken {r} (le : b ≤ d) (h : legal m b r) : legal m d r := by
  obtain ⟨x,y,z,_⟩ := tags h
  exact restrict h ⟨Nat.le_trans (lens x) le,Nat.le_trans (lens y) le,Nat.le_trans (lens z) le⟩

theorem same_insert (le : b ≤ d) {xs : DB}
    (h : ∀ r ∈ xs, legal m d r → Short b r) (s : DB) :
    insertAll m b s xs = insertAll m d s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have eq : legal m b a = legal m d a := Bool.eq_iff_iff.mpr
      ⟨weaken le,fun x => restrict x (h a (.head _) x)⟩
    change insertAll m b (addFresh m b s a) xs = insertAll m d (addFresh m d s a) xs
    rw [ih (fun r hr => h r (.tail _ hr))]
    simp only [addFresh,eq]

theorem kept (v : Valid m d s) (run : (drive m d (rules e m) i s).1 = some u) :
    s ⊆ u ∧ Paid m d u (rules e m s).rows := by
  induction i generalizing s with
  | zero => contradiction
  | succ i ih =>
    rw [Gen.drive] at run
    dsimp only at run
    have g := grows m d s (rules e m s).rows
    have p := paid_insert m d s (rules e m s).rows
    obtain ⟨v',h⟩ := growth v (rules e m s).rows
    split at run
    · rename_i k
      have eq := h.resolve_right (by omega)
      rw [eq] at p
      cases run
      exact ⟨List.Subset.refl _,p⟩
    · have a := (ih v' run).1
      exact ⟨List.Subset.trans g a,fun r hr l => a (p r hr l)⟩

theorem clear_round (le : b ≤ d) (v : Valid m d s)
    (run : (drive m d (rules e m) i s).1 = some u) (c : Clear m b u) :
    Clear m b s ∧ Clear m b (rules e m s).rows := by
  obtain ⟨a,p⟩ := kept v run
  exact ⟨fun r hr => c r (a hr),fun r hr t l => c r (p r hr (weaken le l)) t l⟩

/-- Fuel can differ. Until either run witnesses an excessive copy,
    both runs install exactly the same rows in exactly the same order. -/
theorem lockstep (le : b ≤ d) (v : Valid m b s)
    (low : (drive m b (rules e m) i s).1 = some u)
    (high : (drive m d (rules e m) j s).1 = some w)
    (c : Clear m b u ∨ Clear m b w) : u = w := by
  induction i generalizing j s with
  | zero => contradiction
  | succ i ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      have vd : Valid m d s := ⟨v.unique,fun r hr => weaken le (v.all r hr)⟩
      obtain ⟨cs,cr⟩ := c.elim (clear_round (Nat.le_refl _) v low) (clear_round le vd high)
      have eq : insertAll m b s (rules e m s).rows = insertAll m d s (rules e m s).rows := by
        apply same_insert le
        intro r hr l
        have a := (tags l).1
        simp only [small,Bool.and_eq_true,decide_eq_true_eq] at a
        exact guarded e v cs cr r hr a.1.1.1 (tags l).2.2.2
      rw [Gen.drive] at low high
      dsimp only at low high
      rw [← eq] at high
      split at low
      · rename_i z
        rw [if_pos z] at high
        exact Option.some.inj (low.symm.trans high)
      · rename_i z
        rw [if_neg z] at high
        exact ih (growth v _).1 low high

theorem agree {x : Bridge.E} (le : b ≤ d)
    (c : Clear (domain (bytes x)) b (dataBase b x) ∨ Clear (domain (bytes x)) b (dataBase d x)) :
    dataBase b x = dataBase d x :=
  lockstep le ⟨by simp,by simp⟩ (stable b x).1 (stable d x).1 c

#print axioms agree
end Carry.Minimum
