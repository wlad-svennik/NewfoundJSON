import Extent
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}

theorem Val.tree (h : Val L c t x m) : nodes x+2 ≤ unitCost L*m := by
  induction m using Nat.strongRecOn generalizing t x with
  | ind m ih =>
    have a : 6*L.cap+12 ≤ unitCost L := Nat.le_refl _
    have w := wpos c t.h.length
    have hi := Nat.le_trans a (Nat.le_mul_of_pos_right (unitCost L) w)
    cases h.view with
    | lit _ j _ _ =>
      have := Nat.mul_le_mul_left (unitCost L) (Nat.le_mul_of_pos_right (W c t.h.length) j)
      simp only [nodes];omega
    | prim => simp only [nodes];omega
    | part _ _ r | predicate _ _ r | reducer _ _ r =>
      obtain ⟨_,_,v⟩ := r
      have := ih _ (by omega) v
      simp only [nodes,Nat.mul_add];omega
    | array _ _ _ r =>
      have := seq_bound r (fun l => ih _ (by omega))
      rw [Nat.mul_add];omega
    | obj _ r o =>
      have := dict_bound r (fun l => ih _ (by omega))
      rw [Nat.mul_add,Nat.mul_add]
      cases o with
      | nil => simp only [table,nodes];omega
      | some _ g =>
        obtain ⟨_,_,v⟩ := g
        have z := ih _ (by omega) v
        simp only [table,nodes] at z ⊢;omega
    | @lam p q b ρ r t n _ hp _ hc sh s _ =>
      have base := Nat.le_mul_of_pos_left (W c t.h.length) (show 0 < 1+t.w by omega)
      have cost := Nat.mul_le_mul_left (unitCost L) base
      have cap := hc.2.1
      have pp := patPins hp
      have st := sh.extent
      rw [patNames hp,under] at st
      have := load_bound s (fun l => ih _ (by omega))
      rw [nodes,Nat.mul_add];omega

def gap : Goal → Nat
  | .one _ => 0
  | .row .. | .fields .. => 2
def spare : Goal → Nat
  | .fields _ fb => bonus fb
  | _ => 0
theorem Work.tree {g} (h : Work L c g x m) :
    nodes x + 1 + spare g ≤ unitCost L*m+gap g := by
  have w : ∀ i, 12 ≤ unitCost L*W c i := fun i =>
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (wpos _ _))
  have a : 12 ≤ unitCost L := Nat.le_add_left _ _
  induction h with
  | done g | ref _ g =>
    obtain ⟨_,_,v⟩ := g
    have := v.tree
    simp only [spare,gap,nodes];omega
  | @array _ t =>
    have := w t.h.length
    simp only [Nat.mul_add,spare,gap] at *;omega
  | @obj _ t fb =>
    have := w t.h.length
    cases fb <;> simp only [table,spare,bonus,gap,nodes,Nat.mul_add] at * <;> omega
  | _ =>
    simp only [spare,gap,bonus,nodes,binary,arr,List.foldr,Nat.mul_add,Nat.mul_one] at * <;> omega
end Carry
