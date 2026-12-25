import Lean
open Lean Meta Elab Tactic
namespace Carry.Work
/-- Apply monotonicity only at explicit additions and multiplications.
    Avoid evaluating the large constant expressions during unification. -/
elab "poly_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let_expr LE.le _ _ x y := t | failure
  if x == y then
    g.assign (← mkAppM ``Nat.le_refl #[x])
    replaceMainGoal []
  else
    let lem ← if x.isAppOf ``HAdd.hAdd || x.isAppOf ``Nat.add then pure ``Nat.add_le_add
      else if x.isAppOf ``HMul.hMul || x.isAppOf ``Nat.mul then pure ``Nat.mul_le_mul
      else failure
    replaceMainGoal (← g.apply (mkConst lem))
end Carry.Work
