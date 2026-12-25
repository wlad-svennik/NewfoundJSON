import AdditiveData
import Top

namespace Carry.Linear
open Bridge Clock
variable {b n : Nat} {x y : E} {α β : Type} {P : Nat → α → Prop} {Q : Nat → β → Prop}

/-- One digit and a sign per event, plus the narrower operand for a
    product. This bound is independent of the certificate. -/
def gain (xs : List E) := (xs.map fun x => 2 + increment x).sum
theorem gain_append (xs ys) : gain (xs ++ ys) = gain xs + gain ys := by
  induction xs <;> simp_all [gain,Nat.add_assoc]
theorem gain_cons (x xs) : gain (x::xs) = 2 + increment x + gain xs := by
  simp [gain]
def Seen (b : Nat) (xs : List E) := ∀ x ∈ xs, width x ≤ b
def Tracks (b : Nat) (r : Count α) (P : Nat → α → Prop) := match r with
  | .fail t _ => Seen (b+gain t) t
  | .done t x => Seen (b+gain t) t ∧ P (b+gain t) x

theorem chain {r : Count α} {f : α → Count β} (h : Tracks b r P)
    (k : ∀ n x, b ≤ n → P n x → Tracks n (f x) Q) : Tracks b (r >>= f) Q := by
  cases r with
  | fail => exact h
  | done xs a =>
    obtain ⟨s,p⟩ := h
    have q := k _ a (by omega) p
    change Tracks b (Count.add xs (f a)) Q
    cases e : f a <;> rw [e] at q <;>
      simp only [Tracks,Count.add,gain_append,←Nat.add_assoc,
        Seen,List.forall_mem_append,and_assoc] at q ⊢ <;>
      exact ⟨fun z hz => Nat.le_trans (s z hz) (Nat.le_add_right _ _),q⟩

theorem pureT {a : α} (h : P b a) : Tracks b (Count.ok a) P :=
  ⟨by simp [Seen],h⟩
theorem err {s} : Tracks b (Count.error s) P := by simp [Tracks,Count.error,Seen]
theorem entry {r : Count α} (w : width x ≤ b) (h : Tracks (b+(2+increment x)) r P) :
    Tracks b (Count.add [x] r) P := by
  cases r <;> simp only [Count.add,Tracks,List.singleton_append,gain_cons,
    Seen,List.forall_mem_cons,and_assoc] at h ⊢ <;> rename_i t _ <;>
    rw [← Nat.add_assoc b] <;>
    exact ⟨by omega,h⟩

abbrev Out {R : E → Prop} (n : Nat) (z : Subtype R) := OK n z.val
abbrev Many {R : List E → Prop} (n : Nat) (z : Subtype R) := ∀ v ∈ z.val, OK n v
abbrev Base (b : Nat) := floatLimit+6 ≤ b
abbrev Children (go : Child x) := ∀ z h {n}, Base n → OK n z → Tracks n (go z h) Out
abbrev Calls (go : Next x y) := ∀ z h {n}, Base n → OK n z → Tracks n (go z h) Out

theorem walkT {f : E → E} {all : List E} {go : ∀ x, x ∈ all → Result (f x)}
    (ih : ∀ z h {n}, Base n → OK n (f z) → Tracks n (go z h) Out)
    {xs acc sub inv} (l : Base b) (s : ∀ z ∈ xs, OK b (f z)) (a : ∀ z ∈ acc, OK b z) :
    Tracks b (walk f go xs acc sub inv) Many := by
  induction xs generalizing b acc with
  | nil => rw [walk];apply pureT;simpa [Many] using a
  | cons x xs it =>
    rw [walk]
    apply chain (ih _ _ l (s _ (.head _)))
    rintro n ⟨v,hv⟩ le g
    apply it (Nat.le_trans l le) (fun _ hz => (s _ (.tail _ hz)).lift le)
    exact List.forall_mem_cons.mpr ⟨g,fun _ hz => (a _ hz).lift le⟩

theorem itemsT {f : E → E} {xs : List E} {go : ∀ x, x ∈ xs → Result (f x)}
    (ih : ∀ z h {n}, Base n → OK n (f z) → Tracks n (go z h) Out)
    (l : Base b) (s : ∀ z ∈ xs, OK b (f z)) : Tracks b (mapItems f xs go) Many :=
  walkT ih l s (by simp)

theorem plainT {xs} {go : Child (arr xs)} (ih : Children go) (l : Base b)
    (s : OK b (arr xs)) : Tracks b (plainArray xs go) Out := by
  unfold plainArray
  apply chain (itemsT (f:=id) (fun _ h => ih _ (.arrayItem h)) l (array.mp s))
  rintro _ ⟨ys,_⟩ _ g
  exact pureT (array.mpr g)

theorem readT {v : Result x} (h : Tracks b v Out) :
    Tracks b (readBool v) (fun _ _ => True) := by
  unfold readBool
  apply chain h
  intro n z _ _
  split <;> first | exact pureT trivial | exact err

theorem chooseT {c t e} {go : Next (.fn "If") (arr [c,t,e])} (ih : Calls go)
    (l : Base b) (a : OK b (arr [c,t,e])) : Tracks b (choose c t e go) Out := by
  simp only [array,List.forall_mem_cons] at a
  unfold choose
  apply chain (readT (ih _ _ l a.1))
  rintro n ⟨flag,h⟩ le _
  cases flag
  · apply chain (ih _ _ (Nat.le_trans l le) (a.2.2.1.lift le))
    rintro _ ⟨_,_⟩ _ v;exact pureT v
  · apply chain (ih _ _ (Nat.le_trans l le) (a.2.1.lift le))
    rintro _ ⟨_,_⟩ _ v;exact pureT v

theorem boolOK (l : Base b) (v) : OK b (boolLit v) := by
  have m : 5 ≤ b := by unfold Base at l;omega
  apply OK.lift (b:=5) _ m
  cases v <;> unfold OK <;> decide

theorem logicT {o hop a c} {go : Next (.fn o) (arr [a,c])} (ih : Calls go)
    (l : Base b) (z : OK b (arr [a,c])) : Tracks b (logic o hop a c go) Out := by
  simp only [array,List.forall_mem_cons] at z
  unfold logic
  apply chain (readT (ih _ _ l z.1))
  rintro n ⟨flag,h⟩ le _
  dsimp only
  split
  · exact pureT (boolOK (Nat.le_trans l le) _)
  · apply chain (readT (ih _ _ (Nat.le_trans l le) (z.2.1.lift le)))
    rintro _ ⟨v,_⟩ m _;exact pureT (boolOK (Nat.le_trans (Nat.le_trans l le) m) v)
end Carry.Linear
