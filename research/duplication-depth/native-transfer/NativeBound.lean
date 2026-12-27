import EraseEngine
import Transfer
namespace Clock
open Bridge
open Count (erase)

theorem eraseEvaluate (x) (h : CallsEnd x) :
    erase (evaluate ⟨x,h⟩) = Native.evaluate ⟨x,h⟩ := by
  induction h with
  | intro x _ ih =>
    rw [evaluate.eq_1,Native.evaluate.eq_1,erase_add]
    exact eraseStep (fun y r => ih y r)

theorem eraseExecute {σ δ g ds x} (gs : Globals g δ) (pr : Progress δ σ) (ok : accepts g ds x = true) :
    erase (execute σ ds x gs pr ok) = Native.execute σ ds x gs pr ok := by
  induction ds generalizing σ δ g with
  | nil =>
    rw [execute,Native.execute,erase_bind,eraseEvaluate]
    rfl
  | cons z ds ih =>
    cases z
    rw [execute,Native.execute]
    dsimp only
    rw [erase_bind,eraseEvaluate]
    congr 1;funext v;cases v
    dsimp only
    rw [erase_bind,ih]
    rfl

theorem eraseRun (ds x) : (Clock.run ds x).erase = Native.run ds x := by
  unfold Clock.run Native.run
  split
  · rename_i a
    rw [←eraseExecute]
    cases execute emptyDefs ds x initial_globals (fun _ _ => .refl) a <;> rfl
  · rfl
end Clock

namespace Carry
open Bridge
/-- Equal parsed syntax, an arbitrary accepted certificate and no
    assumptions on the execution. Failure includes the work up to the error. -/
theorem native_transfer {ds x e d ev} (same : Aligned ds x e)
    (ok : Depth.check e d ev = true) :
    (Clock.run ds x).erase = Native.run ds x ∧
    visits (Clock.run ds x) ≤ calls (inputSize ds x e) d ∧
    Sized (treeBound (inputSize ds x e) d) (trace (Clock.run ds x) ++ results (Clock.run ds x)) ∧
    ∀ k (cost : E → Nat), (∀ u, cost u ≤ ((inputSize ds x e)+nodes u+1)^k) →
      bill cost (Clock.run ds x) ≤ polynomial (inputSize ds x e) d k := by
  obtain ⟨size,num⟩ := bound same ok
  exact ⟨Clock.eraseRun ds x,num,size,fun _ _ h => bills size num h⟩
#print axioms native_transfer

theorem native_meter {ds x e d ev} (same : Aligned ds x e)
    (ok : Depth.check e d ev = true) (k : Nat) :
    bill (fun u => ((inputSize ds x e) + nodes u + 1)^k) (Clock.run ds x) ≤ polynomial (inputSize ds x e) d k :=
  (native_transfer same ok).2.2.2 k _ fun _ => Nat.le_refl _

theorem native_output {ds x e d ev v} (same : Aligned ds x e)
    (ok : Depth.check e d ev = true) (done : Native.run ds x = .ok v) :
    nodes v ≤ treeBound (inputSize ds x e) d := by
  obtain ⟨erase,_,size,_⟩ := native_transfer same ok
  rw [done] at erase
  cases he : Clock.run ds x <;> rw [he] at size erase
  · cases erase
    exact (size _ (List.mem_append_right _ (.head _))).1
  · contradiction

/-- The depth calculus has no global flattening rule. An aligned root
    therefore still uses the original evaluator, as the meter requires. -/
private theorem not_flatten {L σ u x} (a : Shape L (refs σ) .tm u x) :
    x ≠ .fn "Flatten" := by
  intro eq
  cases a <;> try contradiction
  case prim b => cases eq; exact (by decide : ¬ Builtin "Flatten") b
  case array vs _ _ _ => cases vs <;> contradiction
  case obj fb _ _ _ _ => cases fb <;> contradiction

private theorem plain_root {L u x} (a : ∀ σ, Shape L (refs σ) .tm u (link σ x)) :
    (Native.Flatten.splitRoot x).1 = false := by
  rw [Native.Flatten.splitRoot.eq_def]
  split
  · have b := a emptyDefs
    simp only [link] at b
    generalize eq : E.ap _ _ = y at b
    cases b <;> try contradiction
    case app f _ => cases eq; exact (not_flatten f rfl).elim
    case neg => simp at eq
    case bin h _ _ =>
      unfold binary at eq
      have z := E.fn.inj (E.ap.inj eq).1
      subst_vars
      exact ((by decide : ¬ Bin "Flatten") h).elim
    case array vs _ _ _ => cases vs <;> contradiction
    case obj fb _ _ _ _ => cases fb <;> contradiction
  · rfl

theorem Same.ordinary {L ds x e} (r : Same L ds x e) :
    Native.Flatten.enabled ds x = false := by
  induction r with
  | done d => exact plain_root d
  | more d _ _ ih => simp [Native.Flatten.enabled,plain_root d,ih]

theorem Aligned.ordinary {ds x e} (a : Aligned ds x e) :
    Native.Flatten.enabled ds x = false := by
  obtain ⟨_,_,r⟩ := a
  exact r.ordinary

/-- The text wrapper runs the original parser and finitary check.
    The trace records evaluator work only. -/
def countedText (src : String) : Clock.Count E :=
  match Native.Text.parse src with
  | .error msg => .error msg
  | .ok (ds,t) =>
    match Native.Purity.check ds t with
    | .error msg => .error msg
    | .ok () => Clock.run ds t

theorem text_transfer {src ds x e d ev} (parsed : Native.Text.parse src = .ok (ds,x))
    (same : Aligned ds x e) (ok : Depth.check e d ev = true) (k : Nat) :
    (countedText src).erase = Native.evalText src ∧
    bill (fun u => ((inputSize ds x e) + nodes u + 1)^k) (countedText src) ≤ polynomial (inputSize ds x e) d k := by
  rw [countedText,Native.evalText,parsed]
  dsimp only
  cases purity : Native.Purity.check ds x with
  | error => exact ⟨rfl,Nat.zero_le _⟩
  | ok u =>
    cases u
    rw [Native.Flatten.run_plain (Native.Purity.placed_of_check purity) same.ordinary]
    exact ⟨Clock.eraseRun _ _,native_meter same ok k⟩

#print axioms native_meter
#print axioms native_output
#print axioms text_transfer
end Carry
