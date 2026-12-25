import MatchTime
namespace Carry.Front
open Native.Text Bridge
open Depth.Fast (prepare prepareRate)
open Work (Polynomial Order)

/-- One scan for every scope or key lookup, one more for duplicate
    binders, plus reconstruction of the proposed code for comparison. -/
def alignRate (u m : Nat) := (10+u+lookupRate m)*lookupRate m
def alignCost (r : Request) (ds x) :=
  let e := r.source
  let m := room (requestSize r)+parsedSize ds x
  (1+programVisits ds x e)*alignRate (prepare e) m

noncomputable def alignPrice (n : Nat) :=
  (1+(1+n))*alignRate (prepareRate n) (room n+parsedLimit n)

theorem text_le (r : Request) : r.text.utf8ByteSize ≤ requestSize r := by unfold requestSize;omega
theorem cert_le (r : Request) :
    certificateSize r.source r.depth r.evidence ≤ requestSize r := Nat.le_add_left _ _

theorem parsed_mono {a b} (h : a ≤ b) : parsedLimit a ≤ parsedLimit b := by
  unfold parsedLimit limit atomRate
  repeat' first | poly_step | exact h

theorem align_time {r : Request} {ds x} (p : parse r.text = .ok (ds,x)) :
    alignCost r ds x ≤ alignPrice (requestSize r) := by
  have small := (limits (cert_le r)).1
  have s := Depth.Fast.prepare_time small
  have a := Nat.le_trans ((parser r.text).2 ds x p) (parsed_mono (text_le r))
  have b := Nat.le_trans (program_le ds x r.source) (Nat.add_le_add_left small 1)
  unfold alignCost alignPrice alignRate lookupRate
  dsimp only
  repeat' first | poly_step | exact a | exact b | exact s

def validate (r : Request) : Option (Bindings × E) := do
  let (ds,x) ← (parse r.text).toOption
  if inputSize ds x r.source ≤ allowanceFor r.text.utf8ByteSize then
    if approved r.keys ds x r.source r.depth r.evidence then some (ds,x) else none
  else none

def after : Option (Bindings × E) → Option (Except String E)
  | none => none
  | some (ds,x) => some (match Native.Purity.check ds x with
      | .error msg => .error msg
      | .ok () => Native.run ds x)

theorem validate_exact (r : Request) :
    after (validate r) = runChecked r.keys r.text r.source r.depth r.evidence := by
  unfold validate runChecked
  cases parse r.text with
  | error => rfl
  | ok z =>
    obtain ⟨ds,x⟩ := z
    simp only [Except.toOption,bind,Option.bind,executeChecked]
    split
    · split <;> rfl
    · rfl

def cost (fee : Num.Q → Nat) (r : Request) :=
  parserCost fee r.text+(inspected r.source r.depth r.evidence).ticks+
    match parse r.text with
    | .error _ => 0
    | .ok (ds,x) => alignCost r ds x

noncomputable def price (F n) :=
  parserPrice F n+checkPrice n+alignPrice n

open Bit in
theorem parser_mono {a b F} (h : a ≤ b) :
    parserPrice F a ≤ parserPrice F b := by
  unfold parserPrice byWidth syntaxPrice lexRate limit
  repeat' first | poly_step | exact h

theorem cost_le {fee F} (h : Bit.FormatBound fee F) (r : Request) :
    cost fee r ≤ price F (requestSize r) := by
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_trans (parse_time h _) (parser_mono (text_le r)))
    (inspection_le (cert_le r))) ?_
  split
  · exact Nat.zero_le _
  · exact align_time (by assumption)

theorem align_poly : Polynomial (fun n => alignPrice n) := by
  unfold alignPrice alignRate Depth.Fast.prepareRate Depth.Fast.headerRate Depth.Fast.shapeRate
    Depth.Fast.useRate lookupRate room Depth.envelope parsedLimit limit atomRate
  prove_poly

theorem price_poly (F) : Polynomial (fun n => price F n) :=
  Polynomial.add (Polynomial.add (parse_poly F) check_poly) align_poly

open Bit in
set_option maxHeartbeats 1500000 in
theorem price_order (F) : Order (fun n => price F n) 11 := by
  have p := parse_order F
  have q : Order (fun n => alignPrice n) 11 := by
    unfold alignPrice alignRate Depth.Fast.prepareRate Depth.Fast.headerRate Depth.Fast.shapeRate
      Depth.Fast.useRate lookupRate room Depth.envelope parsedLimit limit atomRate
    prove_order
    decide
  exact Order.weaken (Order.add (Order.add p check_order) q) (by decide)

/-- No successful decode, alignment, acceptance or evaluation premise is
    needed once the source text and decoded proposal have been supplied. -/
theorem front_end (fee : Num.Q → Nat) :
    ∃ K, ∀ r : Request, after (validate r) =
      runChecked r.keys r.text r.source r.depth r.evidence ∧
      cost fee r ≤ K*(requestSize r+1)^11 := by
  obtain ⟨F,h⟩ := Bit.format_bound fee
  exact ⟨price F 1,fun r => ⟨validate_exact r,Nat.le_trans (cost_le h r) (price_order F _)⟩⟩
#print axioms front_end
end Carry.Front
