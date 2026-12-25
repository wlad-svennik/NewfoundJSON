import GateTime
namespace Carry.Front
open Native.Text Carry.Work

def driverPrice (p : Nat) := (linkPrice p+2)*p+1

noncomputable def combined (F K d n : Nat) :=
  price F n + (driverPrice (parsedLimit n) + K*(n+1)^(69+28*d))

theorem combined_order (F K d) :
    Order (fun n => combined F K d n) (69+28*d) := by
  have a : Order (fun n => driverPrice (parsedLimit n)) 6 := by
    unfold driverPrice linkPrice parsedLimit limit atomRate
    prove_order
    decide
  have b : Order (fun n => n+1) 1 := Order.add Order.input (Order.const 1)
  apply Order.weaken (Order.add (price_order F)
    (Order.add a (Order.mul (Order.const K) (Order.pow (69+28*d) b))))
  omega

/-- Loop-carried tuple names may repeat in expanded syntax. Charge the
    linking pass on the quadratic syntax bound, but use the existing
    source-length measurement for events and rendering. -/
theorem combined_bound (fee : Bridge.Num.Q → Nat) (d : Nat) :
    ∃ K, ∀ {line answer r}, replay line = some answer → decode line = .ok r → r.depth = d →
      ∃ ds x, parse r.text = .ok (ds,x) ∧ Native.evalText r.text = answer ∧
        ∀ pretty, (output pretty answer).1 = Native.process r.text false pretty ∧
          cost fee r + (schedule fee ds x (countedText r.text) + (output pretty answer).2) ≤
            K*(requestSize r+1)^(69+28*d) := by
  obtain ⟨F,f⟩ := Bit.format_bound fee
  obtain ⟨K,t⟩ := Work.combined_order F d
  refine ⟨combined F K d 1,?_⟩
  intro line answer r acc dec hd
  obtain ⟨r',ds,x,eq,p,_,_,e,er,_,m,_⟩ := checked_program acc
  rw [dec] at eq
  cases eq
  subst d
  have s := Nat.le_trans ((parser r.text).2 ds x p) (parsed_mono (text_le r))
  have link : driverPrice (parsedSize ds x) ≤ driverPrice (parsedLimit (requestSize r)) := by
    unfold driverPrice linkPrice
    repeat' first | poly_step | exact s
  refine ⟨ds,x,p,e,?_⟩
  intro pretty
  obtain ⟨a,b⟩ := output_ok pretty e er m
  refine ⟨a,Nat.le_trans ?_ (combined_order F K r.depth (requestSize r))⟩
  apply Nat.add_le_add (cost_le f r)
  have ab := Nat.add_le_add (scheduled f m ds x) b
  have z := Nat.le_trans (t r.text.utf8ByteSize) (Nat.mul_le_mul_left K
    (Nat.pow_le_pow_left (Nat.add_le_add_right (text_le r) 1) _))
  unfold total at ab z
  unfold driverPrice at link ⊢
  omega

#print axioms combined_bound
end Carry.Front
