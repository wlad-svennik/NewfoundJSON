import FrontBill
namespace Carry.Front
open Depth.Fast
open Carry.Work (Polynomial Order)

/-- A primitive query can scan an association list. Allow a comparison
    of an entire history or name at every row. Include the lowered code
    volume even on rejected inputs. -/
def lookupRate (n : Nat) := 20*(1+n)*(1+n)
def room (n : Nat) := n+Depth.envelope n
def checkPrice (n : Nat) :=
  (prepareRate n + Depth.Fast.charge n (room n)) * lookupRate (room n)

def inspected (e : Depth.Expr) (d : Nat) (ev : Depth.Evidence) : Test :=
  let v := verify e.lower d ev
  let n := certificateSize e d ev
  ⟨e.uses.isEmpty && decide e.positions.Nodup && e.wf && v.ok,
   (prepare e + v.ticks) * lookupRate (room n)⟩

theorem same_decision (e d ev) :
    (inspected e d ev).ok = Depth.check e d ev ∧
    (inspected e d ev).ok =
      (e.uses.isEmpty && decide e.positions.Nodup && e.wf && Depth.verify e.lower d ev) := by
  refine ⟨rfl,?_⟩
  simp only [inspected,verify_eq]

theorem limits {e d ev n} (h : certificateSize e d ev ≤ n) :
    Depth.Fast.span e ≤ n ∧ count ev ≤ n := by
  unfold certificateSize evidenceSpace at h;omega

theorem room_mono {a b} (h : a ≤ b) : room a ≤ room b := by
  unfold room Depth.envelope
  repeat' first | poly_step | exact h

theorem inspection_le {e d ev n} (h : certificateSize e d ev ≤ n) :
    (inspected e d ev).ticks ≤ checkPrice n := by
  obtain ⟨s,c⟩ := limits h
  have b := bounded c
  have a : Depth.envelope (Depth.Fast.span e) ≤ room n := by
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    unfold Depth.envelope
    repeat' first | poly_step | exact s
  refine Nat.mul_le_mul (Nat.add_le_add (prepare_time s) (check_time d b a)) ?_
  change lookupRate (room (certificateSize e d ev)) ≤ lookupRate (room n);unfold lookupRate
  repeat' first | poly_step | exact room_mono h

theorem check_poly : Polynomial (fun n => checkPrice n) := by
  unfold checkPrice prepareRate headerRate shapeRate useRate Depth.Fast.charge callRate
    lambdaRate copyRate mergeRate iterRate screenRate foldRate turnRate pairBill walkRate groupRate forks chain unit loop lookupRate room
    Depth.envelope
  prove_poly

theorem check_order : Order (fun n => checkPrice n) 10 := by
  unfold checkPrice prepareRate headerRate shapeRate useRate Depth.Fast.charge callRate
    lambdaRate copyRate mergeRate iterRate screenRate foldRate turnRate pairBill walkRate groupRate forks chain unit loop lookupRate room
    Depth.envelope
  prove_order
  decide

theorem checker_polynomial :
    ∃ P, Polynomial P ∧ ∀ e d ev, (inspected e d ev).ok = Depth.check e d ev ∧
      (inspected e d ev).ticks ≤ P (certificateSize e d ev) :=
  ⟨_,check_poly,fun _ _ _ => ⟨(same_decision _ _ _).1,inspection_le (Nat.le_refl _)⟩⟩

#print axioms checker_polynomial
#print axioms check_order
end Carry.Front
