import AdditiveCalls
namespace Carry.Linear
open Bridge Clock
variable {b n : Nat} {x y : E}

theorem applyT {g h} {go : Child (.ap x y)} (ih : Children go) (l : Base b)
    (s : OK b g) (a : OK b y) : Tracks b (applyFn x y g h go) Out := by
  have normal : Tracks b (Carry.eager x y g h go) Out := by
    unfold Carry.eager
    apply chain (ih _ _ l a)
    rintro n ⟨u,hu⟩ le v
    have z := s.lift le
    apply chain (entry (ap.mpr ⟨z,v⟩).2
      (dispatchT (go:=fun _ hc => go _ (.eager h hu hc))
        (fun _ hc => ih _ (.eager h hu hc)) (Nat.le_trans l le) z v))
    rintro _ ⟨_,_⟩ _ w;exact pureT w
  unfold applyFn;dsimp only
  cases g <;> try (rw [Carry.unitBind];exact normal)
  rename_i o
  dsimp only
  split
  · rename_i hop
    cases Native.asArray y with
    | none => dsimp only;rw [Carry.unitBind];exact normal
    | some u =>
      obtain ⟨xs,eq⟩ := u;subst y
      dsimp only
      have k : maths o ∨ o = "neg" → b+2 ≤ b := by
        simp at hop
        rcases hop with rfl|rfl|rfl <;> simp [maths]
      have pr := primitiveT (go:=fun _ hc => go _ (.lazy h hc))
        (fun _ hc => ih _ (.lazy h hc)) l s a (Nat.le_refl _) k
      apply chain (P:=Out)
      · apply chain pr
        rintro _ ⟨_,_⟩ _ v;exact pureT v
      · intro _ z _ v;exact pureT v
  · rw [Carry.unitBind];exact normal

theorem nodeT {go : Child x} (ih : Children go) (l : Base b) (s : OK b x) :
    Tracks b (node x go) Out := by
  cases x <;> rw [node] <;> first | exact err | exact pureT s | skip
  case ref =>
    apply chain (ih _ _ l (ref.mp s).2)
    rintro _ ⟨_,_⟩ _ v;exact pureT v
  case cell =>
    obtain ⟨k,a,c⟩ := cell.mp s
    apply chain (ih _ _ l a)
    rintro n ⟨_,_⟩ le v
    apply chain (ih _ _ (Nat.le_trans l le) (c.lift le))
    rintro m ⟨_,_⟩ ge w
    exact pureT (cell.mpr ⟨by omega,OK.lift v ge,w⟩)
  case obj =>
    apply chain (ih _ _ l (obj.mp s))
    rintro _ ⟨_,_⟩ _ v;exact pureT (obj.mpr v)
  case ap =>
    apply chain (ih _ _ l (ap.mp s).1)
    rintro _ ⟨_,_⟩ le v
    exact applyT ih (Nat.le_trans l le) v ((ap.mp s).2.lift le)

theorem stepT {go : Child x} (ih : Children go) (l : Base b) (s : OK b x) :
    Tracks b (Clock.step x go) Out := by
  cases x <;> try exact nodeT ih l s
  rename_i k a c
  cases k with
  | some => exact nodeT ih l s
  | none =>
    rw [Clock.step.eq_1]
    cases Native.asArray (.cell none a c) with
    | none => exact nodeT ih l s
    | some z =>
      obtain ⟨xs,e⟩ := z
      cases xs with
      | nil => cases e
      | cons u us => cases e; exact plainT ih l s

theorem evalT (h : CallsEnd x) (l : Base b) (s : OK b x) : Tracks b (recE x h) Out := by
  induction h generalizing b with
  | intro x g ih =>
    rw [unfoldE]
    have le : b ≤ b+2 := Nat.le_add_right _ _
    exact entry s.2 (stepT (fun y r => ih y r) (Nat.le_trans l le) (s.lift le))

def Saved (b : Nat) (σ : Defs) := ∀ z, OK b (σ z) ∨ σ z = .g z
theorem linked {σ} (k : Saved b σ) (h : OK b x) : OK b (link σ x) := by
  induction x with
  | g z =>
    rw [link]
    rcases k z with v|e
    · exact ref.mpr ⟨h.2,v⟩
    · rw [e];exact ref.mpr ⟨h.2,h⟩
  | ref _ _ ih => exact ref.mpr ⟨(ref.mp h).1,ih (ref.mp h).2⟩
  | lam _ _ ih => exact lam.mpr ⟨(lam.mp h).1,ih (lam.mp h).2⟩
  | cell _ _ _ ia ib =>
    obtain ⟨l,s,t⟩ := cell.mp h
    exact cell.mpr ⟨l,ia s,ib t⟩
  | ap _ _ ia ib => exact ap.mpr ⟨ia (ap.mp h).1,ib (ap.mp h).2⟩
  | obj _ ih => exact ih h
  | _ => exact h

theorem program {σ ds δ g} {gs : Globals g δ} {pr : Progress δ σ} {ok}
    (l : Base b) (k : Saved b σ) (s : additiveProgram ds x = true) (a : span ds x ≤ b) :
    Tracks b (Clock.execute σ ds x gs pr ok) Out := by
  induction ds generalizing b σ δ g with
  | nil =>
    rw [Clock.execute]
    apply chain (evalT _ l (linked k (x:=x) ⟨s,a⟩))
    rintro _ ⟨_,_⟩ _ v;exact pureT v
  | cons z ds ih =>
    obtain ⟨name,t⟩ := z
    simp only [additiveProgram,Bool.and_eq_true,span,Nat.max_le] at s a
    rw [Clock.execute]
    apply chain (evalT _ l (linked k (x:=t) ⟨s.1,a.2.1⟩))
    rintro n ⟨v,hv⟩ le u
    have ns : Saved n (Native.save σ name v) := by
      intro z
      unfold Native.save;split
      · exact .inl u
      · exact (k z).imp (fun h => h.lift le) id
    apply chain (ih (Nat.le_trans l le) ns s.2 (Nat.le_trans a.2.2 le))
    rintro _ ⟨_,_⟩ _ w;exact pureT w
#print axioms program
end Carry.Linear
