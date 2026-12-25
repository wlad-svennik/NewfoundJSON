import AppPay
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B : Nat} {p q r : Port} {d : H}

theorem Val.credit (h : Val L c t x m) :
    ∃ j, 0 < j ∧ W c t.h.length*j ≤ m ∧ (L.light = false → intDigits x ≤ chunk L*j) := by
  by_cases is : ∃ s, x = .lit "int" s
  · obtain ⟨s,he⟩ := is
    cases h.view with
    | lit _ pos _ sz => cases he;exact ⟨_,pos,Nat.le_refl _,sz⟩
    | @array _ xs => cases xs <;> cases he
    | @obj _ _ _ fb => cases fb <;> cases he
    | _ => cases he
  have z : intDigits x = 0 := by
    unfold intDigits;split
    · exact False.elim (is ⟨_,rfl⟩)
    · rfl
  refine ⟨1,by decide,?_,fun _ => by rw [z];omega⟩
  rw [Nat.mul_one]
  cases h.view with
  | lit _ pos _ _ => exact Nat.le_mul_of_pos_right _ pos
  | _ => (try simp only [Nat.add_mul,Nat.one_mul]) <;> omega

theorem scalarPay {o : String} {go : Next (.fn o) x} {j}
    (op : Bin o ∨ o = "neg") (hk : sc w ∈ p) (pos : 0 < j)
    (le : W c w*j ≤ m) (fit : L.light = false → Supports o x (chunk L*j)) :
    paid L c B m 0 (dispatch _ _ go) p := by
  have no : o ≠ "If" ∧ o ≠ "And" ∧ o ≠ "Or" ∧ o ≠ "Merge" ∧ o ≠ "Map" ∧ o ≠ "Fold" ∧ o ≠ "Filter" := by
    simp [Bin] at op
    rcases op with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;> decide
  rw [dispatch.eq_2,primitive.eq_8]
  · split
    · split
      · rename_i eq
        have hi := Nat.le_trans (floorChunk L) (Nat.le_mul_of_pos_right _ pos)
        exact weaken (ok (literal hk pos (fun h => scalarBound (by omega) (fit h) eq))) le (Nat.le_refl _)
      · exact fail
    · exact fail
  all_goals intros; simp_all

theorem arrStep {xs} {go : Child (arr xs)} : step _ go = plainArray xs go := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change step (.cell none x (arr xs)) go = _
    rw [step.eq_1,show Native.asArray (.cell none x (arr xs)) = _ from recognise (x::xs)]
    rfl

def PairOK (L c q r) (z : E) (j : Nat) :=
  ∃ l u x y, j = l+u ∧ z = arr [x,y] ∧ At (Val L c) q x l ∧ At (Val L c) r y u

theorem pairPay {h : CallsEnd (arr [x,y])}
    (ih : Down L c B (children _ h))
    (le : n+m ≤ B) (u : Job L c q x n) (v : Job L c r y m) :
    Pay L (rate L B) (n+m) (1+(8*n+8*m)) (recE _ h)
      (fun z j => PairOK L c q r z.val j) := by
  rw [unfoldE,arrStep,plainArray]
  apply tick
  · constructor
    · apply fits (m:=n+m) _ le
      have l := u.tree;have t := v.tree
      simp only [gap,spare,arr,List.foldr,nodes,Nat.mul_add] at *;omega
    · intro strict
      have h := room L B
      have l := (u.span strict h.1 (by omega)).1;have t := (v.span strict h.1 (by omega)).1
      simp only [arr,List.foldr,width,keyWidth];omega
  refine post (p:=fun z j => PairOK L c q r (arr z.val) j) ?_ (fun _ _ _ h => ret h)
  rw [mapItems,walk]
  apply bindPay (weaken ((ih _ (.arrayItem (.head _))).job (by omega) u) (Nat.le_refl _) (by omega : 8*n-1 ≤ 8*n))
  rintro ⟨xx,_⟩ l _ left
  dsimp only
  rw [walk]
  refine over (post (p:=Output L c r) (q:=fun z j => ∃ y, z.val = [xx,y] ∧ At (Val L c) r y j)
    (weaken ((ih _ (.arrayItem (.tail _ (.head _)))).job (by omega) v)
      (Nat.le_refl _) (by omega : 8*m-1 ≤ 8*m)) ?_) ?_
  · rintro ⟨yy,_⟩ _ _ g;exact ok ⟨_,rfl,g⟩
  · rintro z n _ ⟨y,eq,right⟩
    exact ⟨_,_,_,_,rfl,congrArg arr eq,left,right⟩
end Carry
