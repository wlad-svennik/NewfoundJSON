import Monotonicity
import ScalarWork
import TextWork
namespace Carry.Work
open Bridge

/-- Per recorded evaluator entry or strict dispatch. Fixed scans cover
    recognition, spine reconstruction and testing a finite set of opcodes.
    The other terms follow the actual helper algorithms. -/
def event (fee : Num.Q → Nat) (x : E) : Nat :=
  100*(1+scanTime x+spine x)+dispatchTime x+Bit.scalarTime fee (bytes x) x

def eventPrice (F M : Nat) :=
  100*(1+M+M)+dispatchPrice M+Bit.scalarPrice F M

open Bit in
set_option maxHeartbeats 900000 in
theorem scalar_mono {m M} (F) (l : m ≤ M) : scalarPrice F m ≤ scalarPrice F M := by
  unfold scalarPrice bothPrice fetchPrice readPrice parsePrice scalePrice decimalPrice
    productPrice outPrice intPrice digitPrice roundPrice window word
  repeat' first | poly_step | exact l

theorem event_time {fee F x M} (f : Bit.FormatBound fee F) (h : bytes x ≤ M) :
    event fee x ≤ eventPrice F M := by
  have := spine_size x
  rw [event,scan_time]
  exact Nat.add_le_add (Nat.add_le_add (by omega) (dispatch_time h))
    (Nat.le_trans (Bit.scalar_time f (Nat.le_refl _)) (scalar_mono F h))

/-- One pass through every definition also pays for the prefix of the
    cache actually built if a program aborts early. -/
def schedule (fee : Num.Q → Nat) (ds : Bindings) (x : E) (r : Clock.Count E) :=
  driver [] ds x + bill (event fee) r

noncomputable def eventBound (F n d) :=
  (calls n d+1)*eventPrice F (byteBound n d)
noncomputable def total (F p n d) :=
  ((linkPrice p+2)*p+1)+eventBound F n d

theorem events {fee F r n d} (f : Bit.FormatBound fee F) (h : Measured r n d) :
    bill (event fee) r ≤ eventBound F n d := by
  refine Nat.le_trans (Bit.sum_bound (xs:=trace r++results r) (cost:=event fee)
    (fun u e => event_time f (h.2.1 u e))) (Nat.mul_le_mul_right _ ?_)
  rw [List.length_append]
  exact Nat.add_le_add h.1 (by cases r <;> simp [results])

theorem scheduled {fee F r n d} (f : Bit.FormatBound fee F) (h : Measured r n d)
    (ds x) : schedule fee ds x r ≤ total F (parsedSize ds x) n d :=
  Nat.add_le_add (driver_time (by rw [volumeNames,Nat.zero_add];exact Nat.le_refl _)) (events f h)

/-- General transfer for identical parsed programs. The schedule is
    independent of the certificate, depth and bounding polynomial. -/
theorem native_primitives (fee : Num.Q → Nat) :
    ∃ F, ∀ {ds x e d ev}, Aligned ds x e → Depth.check e d ev = true →
      (Clock.run ds x).erase = Native.run ds x ∧
      schedule fee ds x (Clock.run ds x) ≤
        total F (parsedSize ds x) (inputSize ds x e) d := by
  obtain ⟨F,h⟩ := Bit.format_bound fee
  exact ⟨F,fun same ok => ⟨Clock.eraseRun _ _,
    scheduled h (native_measured same ok (Nat.le_refl _)) _ _⟩⟩

/-- A uniform bound in parsed size and depth for the checked runner.
    The evaluator events also have a bound in UTF-8 source length. -/
theorem checked_primitives (fee : Num.Q → Nat) :
    ∃ F, ∀ {line answer}, replay line = some answer →
      ∃ r ds x, decode line = .ok r ∧ Native.Text.parse r.text = .ok (ds,x) ∧
        Native.evalText r.text = answer ∧
        let p := parsedSize ds x
        let n := allowanceFor p
        let run := countedText r.text
        run.erase = answer ∧
        schedule fee ds x run ≤ total F p n r.depth ∧
        bill (event fee) run ≤ eventBound F (allowanceFor r.text.utf8ByteSize) r.depth ∧
        ∀ v, answer = .ok v → ∀ pretty,
          let D := printBound (byteBound (allowanceFor r.text.utf8ByteSize) r.depth)
          emitCost (Native.render v pretty) ≤ (D+1)*D := by
  obtain ⟨F,h⟩ := Bit.format_bound fee
  refine ⟨F,?_⟩
  intro line answer accepted
  obtain ⟨r,ds,x,dec,parse,_,_,a,b,ast,src,_,out⟩ := checked_program accepted
  exact ⟨r,ds,x,dec,parse,a,b,scheduled h ast ds x,events h src,
    fun v e pretty => emit_time _ (out v e pretty).2⟩

#print axioms native_primitives
#print axioms checked_primitives
end Carry.Work
