import OutputWork
import PrimitiveCost
namespace Carry.Work

/-- Natural-coefficient polynomials in one variable. Exponents are
    constants, independent of the size variable. -/
inductive Polynomial : (Nat → Nat) → Prop where
  | const (k : Nat) : Polynomial (fun _ => k)
  | input : Polynomial (fun n => n)
  | add {f g} : Polynomial f → Polynomial g → Polynomial (fun n => f n + g n)
  | mul {f g} : Polynomial f → Polynomial g → Polynomial (fun n => f n * g n)
  | pow {f} (k : Nat) : Polynomial f → Polynomial (fun n => f n ^ k)

open Lean Elab Meta Tactic in
/-- Build a proof using just the five constructors above. -/
private partial def derivePoly (x e : Expr) : StateT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some p := (← get).get? e then return p
  let p ← if !e.containsFVar x.fvarId! then
      mkAppM ``Polynomial.const #[e]
    else if e == x then pure (mkConst ``Polynomial.input)
    else if e.isAppOf ``HAdd.hAdd || e.isAppOf ``Nat.add then do
      mkAppM ``Polynomial.add #[← derivePoly x e.appFn!.appArg!,← derivePoly x e.appArg!]
    else if e.isAppOf ``HMul.hMul || e.isAppOf ``Nat.mul then do
      mkAppM ``Polynomial.mul #[← derivePoly x e.appFn!.appArg!,← derivePoly x e.appArg!]
    else if e.isAppOf ``HPow.hPow && !e.appArg!.containsFVar x.fvarId! then do
      mkAppM ``Polynomial.pow #[e.appArg!,← derivePoly x e.appFn!.appArg!]
    else throwError "unexpected dependence on the input in {e}"
  modify (·.insert e p)
  return p

open Lean Elab Meta Tactic in
elab "prove_poly" : tactic => withMainContext do
  let g ← getMainGoal
  let_expr Polynomial f := (← g.getType) | failure
  let p ← lambdaTelescope f fun xs e => do
    let (p,_) ← (derivePoly xs[0]! e).run {}
    return p
  g.assign p
  replaceMainGoal []

open Bit in
set_option maxHeartbeats 2000000 in
theorem fixed_depth (F d : Nat) :
    Polynomial (fun p => total F p (allowanceFor p) d) := by
  unfold total linkPrice eventBound eventPrice dispatchPrice dataPrice betaPrice
    bindPrice scopePrice canonPrice sortPrice price scalarPrice bothPrice fetchPrice readPrice
    parsePrice scalePrice decimalPrice productPrice outPrice intPrice digitPrice roundPrice
    window word calls byteBound ceiling factorLimit treeBound volume Depth.budget Depth.envelope allowanceFor
  prove_poly

/-- Counted work bounded by a single polynomial for all accepted inputs
    at the given depth, including failing runs. -/
theorem uniform (fee : Bridge.Num.Q → Nat) (d : Nat) :
    ∃ P, Polynomial P ∧
      ∀ {line answer r}, replay line = some answer → decode line = .ok r → r.depth = d →
        ∃ ds x, Native.Text.parse r.text = .ok (ds,x) ∧ Native.evalText r.text = answer ∧
          schedule fee ds x (countedText r.text) ≤ P (parsedSize ds x) := by
  obtain ⟨F,h⟩ := checked_primitives fee
  refine ⟨_,fixed_depth F d,?_⟩
  intro line ans r ok dec hd
  obtain ⟨t,ds,x,dt,ps,eq,_,bound,_⟩ := h ok
  rw [dec] at dt
  cases dt
  subst d
  exact ⟨ds,x,ps,eq,bound⟩
/-- Uniform cost and scalar result agreement on the same trace, including
    calls whose primitive returns a language error. -/
theorem primitive_transfer (fee : Bridge.Num.Q → Nat) (d : Nat) :
    ∃ P, Polynomial P ∧
      ∀ {line answer r}, replay line = some answer → decode line = .ok r → r.depth = d →
        ∃ ds x, Native.Text.parse r.text = .ok (ds,x) ∧ Native.evalText r.text = answer ∧
          schedule fee ds x (countedText r.text) ≤ P (parsedSize ds x) ∧
          ∀ op a, let u := Bridge.E.ap (.fn op) a
                  u ∈ trace (countedText r.text) →
                  Bit.scalar (bytes u) op a = Bridge.scalarEval op a ∧
                  Bit.scalarTime fee (bytes u) u + dataTime a ≤ event fee u := by
  obtain ⟨P,poly,ok⟩ := uniform fee d
  refine ⟨P,poly,?_⟩
  intro line ans r h dec hd
  obtain ⟨ds,x,ps,eq,lim⟩ := ok h dec hd
  refine ⟨ds,x,ps,eq,lim,?_⟩
  intro op a u _
  have le : bytes a ≤ bytes u := by unfold u;rw [apSize];omega
  refine ⟨Bit.scalar_matches le _,?_⟩
  unfold event u
  rw [dispatchTime]
  omega

#print axioms fixed_depth
#print axioms uniform
#print axioms primitive_transfer
end Carry.Work
