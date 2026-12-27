import TabCore
import CLI

/-!
Completeness for concrete source strings. No assumption that formatting,
relexing, layout parsing, evaluation or purity inference succeeds.
The result compares the complete named ASTs, before erasure.
-/
namespace Native.Layout
open Bridge

theorem lex_program {src ds e} (p : Text.parse src = .ok (ds,e)) :
    ∃ ts, Text.lex src = .ok ts ∧ (Text.program ts).1 = .ok (ds,e) := by
  unfold Text.parse at p
  cases h : Text.lex src with
  | error _ => rw [h] at p; contradiction
  | ok ts => rw [h] at p; exact ⟨ts,rfl,p⟩

theorem aligned_write {src ts ds e} (lex : Text.lex src = .ok ts)
    (parsed : (Text.program ts).1 = .ok (ds,e))
    (scope : accepts noNames ds e = true) :
    aligned (TabRows.write src) = some ts := by
  unfold aligned
  rw [TabRows.tokens_write lex]
  simp only [Option.bind_eq_bind,Option.bind,parsed,scope]
  rfl

/-- Exact token preservation and exact equality of *all* definitions and
    the result. Includes higher-order variables, even when shadowed. -/
theorem read_write {src ts ds e} (lex : Text.lex src = .ok ts)
    (parsed : (Text.program ts).1 = .ok (ds,e))
    (scope : accepts noNames ds e = true) :
    readProgram (TabRows.write src) = .ok (ts,ds,e) := by
  have h : tokens (TabRows.write src) = .done ts := by
    unfold tokens
    rw [aligned_write lex parsed scope]
  unfold readProgram syntaxOf
  rw [h]
  change solve ((liftResult (Text.program ts).1).bind
    (fun ast => .done (ts,ast))) = _
  rw [parsed]
  rfl

theorem tab_complete {src ds e} (p : Text.parse src = .ok (ds,e))
    (h : accepts noNames ds e = true) :
    ∃ out ts, toTabs src = .ok out ∧ Text.lex src = .ok ts ∧
      Parses out ts ds e ∧ checkSource out = .ok (ts,ds,e) ∧
      evalTabs out = Native.evalText src := by
  obtain ⟨ts,lex,parsed⟩ := lex_program p
  have r := read_iff.mp (read_write lex parsed h)
  have ok := checkSource_iff.mpr ⟨r,accepts_iff.mp h⟩
  refine ⟨TabRows.write src,ts,?_,lex,r,ok,?_⟩
  · simp [toTabs,p,h]
  · unfold evalTabs Native.evalText
    rw [p,ok]
    rfl

/-- The concrete witness works for the declarative scope judgement. -/
theorem every_stratified_program {src ds e} (p : Text.parse src = .ok (ds,e))
    (h : InOrder noNames ds e) :
    WellScoped (TabRows.write src) ds e := by
  obtain ⟨ts,lex,parsed⟩ := lex_program p
  exact ⟨⟨ts,read_iff.mp (read_write lex parsed (accepts_iff.mpr h))⟩,h⟩

/-- Among programs of the ordinary parser, well-scoped tab representations
    exist exactly for the stratified programs. -/
theorem representable_iff {src ds e} (p : Text.parse src = .ok (ds,e)) :
    (∃ out, WellScoped out ds e) ↔ InOrder noNames ds e :=
  ⟨fun ⟨_,h⟩ => h.2, fun h => ⟨_,every_stratified_program p h⟩⟩

/-- A successful run is one useful special case. -/
theorem successful_program {src v} (h : Native.evalText src = .ok v) :
    ∃ out, toTabs src = .ok out ∧ evalTabs out = .ok v := by
  obtain ⟨_,_,p,_,scope,_⟩ := Native.evalText_sound h
  obtain ⟨out,_,printed,_,_,_,same⟩ := tab_complete p scope
  exact ⟨out,printed,same.trans h⟩

/-- The CLI enforces placement as well. Successful ordinary programs always
    pass this extra gate and have the same value after conversion. -/
theorem successful_export {src v} (h : Native.evalText src = .ok v) :
    ∃ out, toTabs src true = .ok out ∧ evalTabs out = .ok v := by
  obtain ⟨_,_,p,_,_,placed,_⟩ := Native.evalText_sound h
  have eq : toTabs src true = toTabs src := by simp [toTabs,p,placed]
  rw [eq]
  exact successful_program h

#print axioms successful_export
#print axioms read_write
#print axioms tab_complete
#print axioms every_stratified_program
#print axioms representable_iff
#print axioms successful_program

end Native.Layout
