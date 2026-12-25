import EraseCalls
namespace Clock
open Bridge
open Count (erase)
variable {x y : E}
def strict (x y g : E) (h : Run .eval x g) (go : Native.Child (.ap x y)) : Native.Result (.ap x y) := do
  let ⟨u,hu⟩ ← go y .actual
  let ⟨v,r⟩ ← Native.dispatch g u (fun c hc => go c (.eager h hu hc))
  return ⟨v,.strict h hu r⟩

theorem eraseApply {g h} {go : Child (.ap x y)} {ng : Native.Child (.ap x y)} (ih : pair go ng) :
    erase (applyFn x y g h go) = Native.applyFn x y g h ng := by
  have normal : erase (Carry.eager x y g h go) = strict x y g h ng := by
    rw [Carry.eager,strict,erase_bind,ih]
    congr 1;funext z
    obtain ⟨u,hu⟩ := z
    dsimp only
    rw [erase_bind,erase_add,eraseDispatch (ng:=fun _ hc => ng _ (.eager h hu hc))
      (fun _ hc => ih _ (.eager h hu hc))]
    rfl
  unfold applyFn Native.applyFn;dsimp only
  cases g <;> try (rw [Carry.unitBind];exact normal)
  rename_i op
  dsimp only
  split
  · cases Native.asArray y with
    | none => dsimp only;rw [Carry.unitBind];exact normal
    | some a =>
      obtain ⟨xs,eq⟩ := a;subst y
      dsimp only
      rw [erase_bind,erase_bind,erasePrim (ng:=fun _ hc => ng _ (.lazy h hc))
        (fun _ hc => ih _ (.lazy h hc))]
      rfl
  · rw [Carry.unitBind];exact normal

theorem eraseNode {go : Child x} {ng : Native.Child x} (ih : pair go ng) :
    erase (node x go) = Native.node x ng := by
  cases x <;> try rfl
  all_goals rw [node,Native.node,erase_bind,ih]
  all_goals try rfl
  all_goals congr 1;funext z;cases z;dsimp only
  all_goals first | exact eraseApply ih | (rw [erase_bind,ih];rfl)

theorem eraseStep {go : Child x} {ng : Native.Child x} (ih : pair go ng) :
    erase (step x go) = Native.step x ng := by
  cases x <;> try exact eraseNode ih
  rename_i k a b
  cases k with
  | some => exact eraseNode ih
  | none =>
    rw [step.eq_1,Native.step.eq_1]
    generalize eq : Native.asArray (.cell none a b) = r
    cases r with
    | none => exact eraseNode ih
    | some z =>
      obtain ⟨xs,e⟩ := z
      cases xs with
      | nil => cases e
      | cons u us => cases e; exact eraseArray ih
end Clock
