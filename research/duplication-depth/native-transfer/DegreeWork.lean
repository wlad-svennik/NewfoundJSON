import PrintedWork
namespace Carry.Work

/-- The constant is the bound evaluated at one. -/
def Order (f : Nat → Nat) (k : Nat) := ∀ n, f n ≤ f 1*(n+1)^k

namespace Order
theorem const (k : Nat) : Order (fun _ => k) 0 := by intro n;simp
theorem input : Order (fun n => n) 1 := by intro n;simp
variable {f g : Nat → Nat} {i j : Nat}
theorem weaken (h : Order f i) (le : i ≤ j) : Order f j :=
  fun n => Nat.le_trans (h n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le))

theorem add (a : Order f i) (b : Order g j) :
    Order (fun n => f n+g n) (max i j) := by
  intro n
  rw [Nat.add_mul]
  exact Nat.add_le_add (a.weaken (Nat.le_max_left _ j) n) (b.weaken (Nat.le_max_right i _) n)

theorem mul (a : Order f i) (b : Order g j) :
    Order (fun n => f n*g n) (i+j) := by
  intro n
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (a n) (b n)

theorem pow (k : Nat) (a : Order f i) : Order (fun n => f n^k) (i*k) := by
  intro n
  rw [Nat.pow_mul,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (a n) k

theorem comp (a : Order f i) (b : Order g j) :
    ∃ K, ∀ n, f (g n) ≤ K*(n+1)^(j*i) := by
  refine ⟨f 1*(g 1+1)^i,fun n => Nat.le_trans (a (g n)) ?_⟩
  rw [Nat.mul_assoc,Nat.pow_mul,←Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (b n) (Nat.pow_pos (by omega))

end Order
open Lean Elab Meta Tactic in
/-- Build a proof using just the growth rules above. -/
private partial def deriveOrder (x e : Expr) : StateT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some p := (← get).get? e then return p
  let p ← if !e.containsFVar x.fvarId! then
      mkAppM ``Order.const #[e]
    else if e == x then pure (mkConst ``Order.input)
    else if e.isAppOf ``HAdd.hAdd || e.isAppOf ``Nat.add then do
      mkAppM ``Order.add #[← deriveOrder x e.appFn!.appArg!,← deriveOrder x e.appArg!]
    else if e.isAppOf ``HMul.hMul || e.isAppOf ``Nat.mul then do
      mkAppM ``Order.mul #[← deriveOrder x e.appFn!.appArg!,← deriveOrder x e.appArg!]
    else if e.isAppOf ``HPow.hPow && !e.appArg!.containsFVar x.fvarId! then do
      mkAppM ``Order.pow #[e.appArg!,← deriveOrder x e.appFn!.appArg!]
    else throwError "unexpected dependence on the input in {e}"
  modify (·.insert e p)
  return p

open Lean Elab Meta Tactic in
elab "prove_order" : tactic => withMainContext do
  let g ← getMainGoal
  let_expr Order f k := (← g.getType) | failure
  let p ← lambdaTelescope f fun xs e => do
    let (p,_) ← (deriveOrder xs[0]! e).run {}
    return p
  let proof ← mkAppM ``Order.weaken #[p, ← mkFreshExprMVar (← mkAppM ``LE.le #[(← inferType p).appArg!, k])]
  g.assign proof
  replaceMainGoal [proof.appArg!.mvarId!]

open Bit in
theorem event_order (F : Nat) : Order (eventPrice F) 4 := by
  change Order (fun m => eventPrice F m) 4
  unfold eventPrice dispatchPrice dataPrice betaPrice bindPrice scopePrice canonPrice
    sortPrice price scalarPrice bothPrice fetchPrice readPrice parsePrice scalePrice
    decimalPrice productPrice outPrice intPrice digitPrice roundPrice window word
  prove_order
  decide

theorem rendering_order : Order renderPrice 4 := by
  change Order (fun m => renderPrice m) 4
  unfold renderPrice printBound
  prove_order
  decide

theorem call_order (d) : Order (fun p => calls (allowanceFor p) d+1) (9+4*d) := by
  unfold calls treeBound volume Depth.budget Depth.envelope allowanceFor
  prove_order
  simp <;> omega

theorem size_order (d) : Order (fun p => byteBound (allowanceFor p) d) (20+8*d) := by
  unfold byteBound ceiling factorLimit treeBound volume Depth.budget Depth.envelope allowanceFor
  prove_order
  simp <;> omega

theorem driver_order : Order (fun p => (linkPrice p+2)*p+1) 3 := by
  unfold linkPrice
  prove_order
  decide

theorem combined_order (F d : Nat) :
    ∃ K, ∀ p, total F p (allowanceFor p) d + renderPrice (byteBound (allowanceFor p) d)
      ≤ K*(p+1)^(89+36*d) := by
  obtain ⟨A,a⟩ := (event_order F).comp (size_order d)
  obtain ⟨B,b⟩ := rendering_order.comp (size_order d)
  let C := calls (allowanceFor 1) d+1
  refine ⟨((linkPrice 1+2)*1+1+C*A)+B,?_⟩
  intro p
  rw [Nat.add_mul _ B,Nat.add_mul _ (C*A)]
  refine Nat.add_le_add (Nat.add_le_add (driver_order.weaken (by omega) p) ?_) ?_
  · have t := Nat.mul_le_mul (call_order d p) (a p)
    rw [Nat.mul_mul_mul_comm,← Nat.pow_add] at t
    rw [show 9+4*d+(20+8*d)*4 = 89+36*d by omega] at t
    exact t
  · exact Nat.le_trans (b p) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

open Bridge Native in
/-- An explicit, deliberately loose exponent for the entire charge. -/
theorem degree_bound (fee : Num.Q → Nat) (d : Nat) :
    ∃ K, ∀ {line answer r}, replay line = some answer → decode line = .ok r → r.depth = d →
      ∃ ds x, Text.parse r.text = .ok (ds,x) ∧ evalText r.text = answer ∧
        ∀ pretty, (output pretty answer).1 = process r.text false pretty ∧
          schedule fee ds x (countedText r.text) + (output pretty answer).2 ≤
            K*(parsedSize ds x+1)^(89+36*d) := by
  obtain ⟨F,f⟩ := Bit.format_bound fee
  obtain ⟨K,k⟩ := combined_order F d
  refine ⟨K,?_⟩
  intro line answer r ok dec hd
  obtain ⟨t,ds,x,dt,ps,_,_,eq,er,ast,_⟩ := checked_program ok
  rw [dec] at dt
  cases dt
  subst d
  refine ⟨ds,x,ps,eq,?_⟩
  intro pretty
  have z := output_ok pretty eq er ast
  exact ⟨z.1,Nat.le_trans (Nat.add_le_add (scheduled f ast ds x) z.2) (k _)⟩

#print axioms degree_bound
end Carry.Work
