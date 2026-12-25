import BitMeter
import Print
import Request

namespace Carry
open Bridge
/-- A single statement about the request consumed by the checked interpreter.
    Source length and depth determine every bound independently of proof size. -/
theorem checked_program {line answer} (h : replay line = some answer) :
    ∃ r ds x, decode line = .ok r ∧ Native.Text.parse r.text = .ok (ds,x) ∧
      Aligned ds x r.source ∧ Depth.check r.source r.depth r.evidence = true ∧
      Native.evalText r.text = answer ∧
      let n := allowanceFor r.text.utf8ByteSize
      let run := countedText r.text
      run.erase = answer ∧
      Measured run (allowanceFor (parsedSize ds x)) r.depth ∧
      Measured run n r.depth ∧
      bill bitCharge run ≤ bitBound n r.depth ∧
      ∀ v, answer = .ok v → ∀ pretty,
        Native.process r.text false pretty = .ok (Native.render v (pretty && pureJSON v)) ∧
        (Native.render v pretty).utf8ByteSize ≤ printBound (byteBound n r.depth) := by
  obtain ⟨r,hr,_⟩ := replay_sound h
  unfold replay at h
  rw [hr] at h
  change runChecked r.keys r.text r.source r.depth r.evidence = some answer at h
  obtain ⟨ans,er,ds,x,parse,same,ok,ast,src⟩ := checked_transfer h
  refine ⟨r,ds,x,hr,parse,same,ok,ans,er,ast,src,bit_bill src,?_⟩
  intro v hv pretty
  rw [hv] at h
  have p := printed_transfer h pretty
  exact ⟨p.1,p.2 pretty⟩
#print axioms checked_program
end Carry
