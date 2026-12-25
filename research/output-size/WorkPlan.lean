import ExecutionCost

namespace Wire.Cost
open Bridge Native

/-- Both certificates describe exactly the same program and input shape. -/
structure Plan where
  size : Wire.Plan
  fuel : Nat
  bound : B
  checked : inferWork fuel size.schema size.defs size.term = some bound

def certify (p : Wire.Plan) (fuel : Nat) : Except String Plan :=
  match h : inferWork fuel p.schema p.defs p.term with
  | some b => .ok ⟨p,fuel,b,h⟩
  | none => .error "work uncertified: unsupported operand, condition or analysis depth"

def Plan.admit (p : Plan) (limit : Nat) := decide (p.bound.val ≤ limit)

/-- Rejections before evaluation have zero evaluator work. The meter
    receives no cost quota. An accepted plan does not need a work cutoff. -/
def Plan.execute (p : Plan) (input : E) : R :=
  let base := p.size
  if validate base.schema input then
    match Purity.check (("INPUT",input)::base.defs) base.term with
    | .error msg => fail msg
    | .ok () => run p.fuel input base.defs base.term
  else fail "input violates the declared shape or byte limits"

theorem Plan.sound (p : Plan) (input : E) :
    (p.execute input).work ≤ p.bound.val ∧ (p.execute input).result ≠ none := by
  simp only [Plan.execute]
  split
  · rename_i valid
    split
    · exact ⟨Nat.zero_le _,by simp [fail]⟩
    · exact work_sound (Nat.le_refl _) p.checked (validate_ok valid)
  · exact ⟨Nat.zero_le _,by simp [fail]⟩

theorem Plan.admitted {p : Plan} {limit : Nat} (ok : p.admit limit = true) (input : E) :
    (p.execute input).work ≤ limit :=
  Nat.le_trans (p.sound input).1 (of_decide_eq_true ok)

/-- A successful metered execution also obeys the original byte certificate.
    The proof passes through the ordinary cached-global evaluation rules. -/
theorem Plan.payload {p : Plan} {input v} (r : Hit (p.execute input) v) :
    pureJSON v = true ∧ (render v false).utf8ByteSize ≤ p.size.bound.val := by
  simp only [Plan.execute] at r
  split at r <;> try solve | cases r
  rename_i valid
  split at r <;> try solve | cases r
  have fit := validate_ok valid
  obtain ⟨m,h⟩ := p.size.checked
  rw [infer,Option.bind_eq_some] at h
  obtain ⟨s,hs,e⟩ := h
  have eq : width s = p.size.bound := Option.some.inj e
  rw [← eq]
  cases run_hit r with
  | more hi he =>
    rw [data_link fit.pure] at hi
    cases data_id fit.pure hi
    have sup : Supports (inputStore p.size.schema) (save emptyDefs "INPUT" input) := by
      intro k; unfold inputStore save; split
      · exact .data fit
      · exact .hole
    have f := prog_ok sup hs he
    exact ⟨f.pure, Wire.payload f⟩

theorem Plan.both {p : Plan} {input v bytes units}
    (bw : p.admit units = true) (bb : p.size.admit bytes = true)
    (r : Hit (p.execute input) v) :
    (p.execute input).work ≤ units ∧ (render v false).utf8ByteSize ≤ bytes :=
  ⟨Plan.admitted bw input,Nat.le_trans (Plan.payload r).2 (of_decide_eq_true bb)⟩

#print axioms Plan.sound
#print axioms Plan.admitted
#print axioms Plan.both
end Wire.Cost
