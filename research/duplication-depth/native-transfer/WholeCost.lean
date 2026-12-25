import GateTime
namespace Carry.Front
open Native.Text Carry.Work

noncomputable def combined (F K d n : Nat) :=
  price F n + K*(parsedLimit n+1)^(69+28*d)

theorem combined_order (F K d) :
    Order (fun n => combined F K d n) (69+28*d) := by
  have a : Order (fun n => parsedLimit n+1) 1 := by
    unfold parsedLimit limit atomRate
    prove_order
    decide
  apply Order.weaken (Order.add (price_order F) (Order.mul (Order.const K) (Order.pow (69+28*d) a)))
  omega

/-- The earlier bound is in parsed size. The parser proof supplies a
    linear conversion to UTF-8 source length. The certificate is a
    separate input whose structural size is charged in requestSize. -/
theorem combined_bound (fee : Bridge.Num.Q → Nat) (d : Nat) :
    ∃ K, ∀ {line answer r}, replay line = some answer → decode line = .ok r → r.depth = d →
      ∃ ds x, parse r.text = .ok (ds,x) ∧ Native.evalText r.text = answer ∧
        ∀ pretty, (output pretty answer).1 = Native.process r.text false pretty ∧
          cost fee r + (schedule fee ds x (countedText r.text) + (output pretty answer).2) ≤
            K*(requestSize r+1)^(69+28*d) := by
  obtain ⟨F,f⟩ := Bit.format_bound fee
  obtain ⟨K,t⟩ := degree_bound fee d
  refine ⟨combined F K d 1,?_⟩
  intro line answer r acc dec hd
  obtain ⟨ds,x,p,e,h⟩ := t acc dec hd
  have s := Nat.le_trans ((parser r.text).2 ds x p) (parsed_mono (text_le r))
  refine ⟨ds,x,p,e,?_⟩
  intro pretty
  obtain ⟨a,b⟩ := h pretty
  refine ⟨a,Nat.le_trans ?_ (combined_order F K d (requestSize r))⟩
  exact Nat.add_le_add (cost_le f r) (Nat.le_trans b (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right s 1) _)))

#print axioms combined_bound
end Carry.Front
