import RenderWork
import PolynomialWork
namespace Carry.Work
open Bridge Native

def renderPrice (D : Nat) := D+(1+(100+10*D)*D)*(1+printBound D)

theorem built {v D} (h : bytes v ≤ D) (layout) :
    let b := build v layout 0 false (leaf "")
    b.str = render v layout ∧ scanTime v + b.time ≤ renderPrice D := by
  have l := build_ok v layout 0 false (leaf "") false D (by unfold bytes at h;omega)
  let b := build v layout 0 false (leaf "")
  have e : b.str = render v layout := l.1
  have n : b.ops ≤ 1+(100+10*D)*D := by
    have t := Nat.mul_le_mul_left (100+10*D) h
    unfold bytes at t;rw [Nat.mul_add] at t
    refine Nat.le_trans l.2 ?_
    rw [leaf_ops]
    rw [Nat.add_mul (100:Nat) (10*D) (content v)] at t
    omega
  refine ⟨e,Nat.add_le_add (by rw [scan_time];exact h) (Nat.le_trans b.safe ?_)⟩
  rw [e];exact Nat.mul_le_mul n (Nat.add_le_add_left (print_size layout h) 1)

/-- Parsing and static checks are outside the charge. On failure the
    evaluator has already constructed the diagnostic. No value is printed. -/
def output (pretty : Bool) : Except String E → Except String String × Nat
  | .error s => (.error s,0)
  | .ok v =>
    let b := build v (pretty && pureJSON v) 0 false (leaf "")
    (.ok b.str,scanTime v+b.time)

theorem output_ok {src ans c m d} (pretty : Bool) (eq : evalText src = ans)
    (er : Clock.Count.erase c = ans) (meas : Measured c m d) :
    (output pretty ans).1 = process src false pretty ∧
    (output pretty ans).2 ≤ renderPrice (byteBound m d) := by
  simp only [process,Bool.false_eq_true,if_false,eq,bind,Except.bind,pure,Except.pure]
  cases ans with
  | error => exact ⟨rfl,Nat.zero_le _⟩
  | ok v =>
    have h : bytes v ≤ byteBound m d := meas.2.1 v
      (List.mem_append_right _ (by cases c <;> simp [Clock.Count.erase] at er; cases er; simp [results]))
    have t := built h (pretty && pureJSON v)
    exact ⟨congrArg Except.ok t.1,t.2⟩

theorem render_poly (d) :
    Polynomial (fun p => renderPrice (byteBound (allowanceFor p) d)) := by
  unfold renderPrice printBound byteBound ceiling factorLimit treeBound volume Depth.budget Depth.envelope allowanceFor
  prove_poly

/-- A single polynomial in parsed size, independent of layout and input.
    Both the answer and the rendered bytes agree with the ordinary interpreter. -/
theorem evaluation_and_rendering (fee : Num.Q → Nat) (d : Nat) :
    ∃ P, Polynomial P ∧
      ∀ {line answer r}, replay line = some answer → decode line = .ok r → r.depth = d →
        ∃ ds x, Text.parse r.text = .ok (ds,x) ∧ evalText r.text = answer ∧
          ∀ pretty, (output pretty answer).1 = process r.text false pretty ∧
            schedule fee ds x (countedText r.text) + (output pretty answer).2 ≤
              P (parsedSize ds x) := by
  obtain ⟨F,f⟩ := Bit.format_bound fee
  refine ⟨_,Polynomial.add (fixed_depth F d) (render_poly d),?_⟩
  intro line answer r ok dec hd
  obtain ⟨t,ds,x,dt,ps,_,_,eq,er,ast,_⟩ := checked_program ok
  rw [dec] at dt
  cases dt
  subst d
  refine ⟨ds,x,ps,eq,?_⟩
  intro pretty
  have z := output_ok pretty eq er ast
  exact ⟨z.1,Nat.add_le_add (scheduled f ast ds x) z.2⟩

#print axioms evaluation_and_rendering
end Carry.Work
