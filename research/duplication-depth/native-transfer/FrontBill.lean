import ParseTime
import Preparation
namespace Carry.Front
open Bridge Native.Text
open Depth.Fast (count)

def numberSpace (n : Nat) := n.log2+1
def historySpace (h : Depth.H) := (h.map fun z => numberSpace z.natAbs + 1).sum
def tagSpace (x : Depth.T) :=
  1+numberSpace x.site+historySpace x.h+numberSpace x.w
def portSpace (p : Depth.Port) := (p.map tagSpace).sum
def pairSpace (p : Depth.T × Depth.T) := tagSpace p.1+tagSpace p.2

/-- Structural length of decoded evidence. Lists are explicit, integer
    payloads are binary and shared occurrences are counted separately. -/
def evidenceSpace (a : Depth.Evidence) :=
  count a + numberSpace a.n + numberSpace a.d + portSpace a.root +
  (a.keys.map numberSpace).sum +
  (a.res.map (fun z => numberSpace z.1.1+historySpace z.1.2+portSpace z.2)).sum +
  (a.kids.map (fun z => tagSpace z.1.1+numberSpace z.1.2+portSpace z.2)).sum +
  (a.answers.map (fun z => pairSpace z.1+portSpace z.2)).sum +
  (a.copies.map (fun z => tagSpace z.1+numberSpace z.2.natAbs+1)).sum +
  (a.merges.map pairSpace).sum +
  (a.free.map (fun z => numberSpace z.1+(z.2.map numberSpace).sum)).sum

def namesSpace : Depth.Pattern → Nat
  | .name s => s.utf8ByteSize
  | .tuple w p => numberSpace w + namesSpace p
  | .endp => 0
  | .next i p q => numberSpace i+namesSpace p+namesSpace q
def payload : Depth.Expr → Nat
  | .var i s => numberSpace i+s.utf8ByteSize
  | .atom i b => numberSpace i+numberSpace b
  | .prim i _ => numberSpace i
  | .lam i p b => numberSpace i+namesSpace p+payload b
  | .app i a b | .arith i a b | .cell i a b => numberSpace i+payload a+payload b
  | .array i w xs => numberSpace i+numberSpace w+payload xs
  | .obj i xs => numberSpace i+payload xs
  | .nil => 0

def certificateSize (e d a) :=
  Depth.Fast.span e + payload e + numberSpace d + evidenceSpace a

def requestSize (r : Request) := r.text.utf8ByteSize +
  (r.keys.map (fun k => 1+k.utf8ByteSize)).sum + certificateSize r.source r.depth r.evidence

/-- Exactly the numeric branch of Native.Text.literal. Integers remain
    text at this point. No decimal work is charged on other tokens. -/
def decimal (s : String) :=
  s.front.isDigit && (s.contains '.' || s.contains 'e' || s.contains 'E')

def token (fee : Num.Q → Nat) (s : String) : Nat :=
  if decimal s then
    let q := Bit.parseFloat s.utf8ByteSize s
    q.2+match q.1 with
      | .ok v => fee v
      | .error _ => 0
  else 0

def tokenPrice (F m) := Bit.parsePrice m+F

open Bit in
theorem token_order (F) : Work.Order (fun m => tokenPrice F m) 2 := by
  unfold tokenPrice parsePrice digitPrice scalePrice decimalPrice roundPrice window
  prove_order
  decide

def Short (ts : List String) (B : Nat) :=
  ∀ t ∈ ts, decimal t = true → t.utf8ByteSize ≤ B

theorem all_short {ts B} (v : Native.Text.volume ts ≤ B) : Short ts B := by
  induction ts generalizing B with
  | nil => simp [Short]
  | cons t ts ih =>
    rw [show Native.Text.volume (t::ts) = t.utf8ByteSize+1+Native.Text.volume ts from rfl] at v
    intro x e h
    rcases List.mem_cons.mp e with rfl|m
    · omega
    · exact ih (by omega) _ m h

open Bit in
theorem token_sum {fee F B} (h : FormatBound fee F) (ts) (q : Short ts B) :
    (ts.map (token fee)).sum ≤ tokenPrice F 1*(B+1)*Native.Text.volume ts := by
  induction ts with
  | nil => simp [Native.Text.volume]
  | cons t ts ih =>
    have tail := ih (fun x m => q x (.tail _ m))
    rw [List.map_cons,List.sum_cons,
      show Native.Text.volume (t::ts) = t.utf8ByteSize+1+Native.Text.volume ts from rfl,Nat.mul_add]
    apply Nat.add_le_add _ tail
    unfold token
    split
    · rename_i hit
      have b := parse_ok (s:=t) (Nat.le_refl _)
      refine Nat.le_trans (show _ ≤ tokenPrice F t.utf8ByteSize from ?_) ?_
      · apply Nat.add_le_add b.2
        rw [b.1];split
        · rename_i v e
          obtain ⟨_,p⟩ := parsed_float e
          exact h _ _ p
        · exact Nat.zero_le _
      · have e := token_order F t.utf8ByteSize
        rw [Nat.pow_two,← Nat.mul_assoc] at e
        exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.succ_le_succ (q t (.head _) hit))))
    · exact Nat.zero_le _

/-- The grammar uses bounded lookahead against fixed keywords.
    Full token passes (key decoding, literal dispatch and diagnostics)
    are charged per token byte, including unused suffixes on failure. -/
def syntaxCost (src : String) :=
  scanTime src.toList {} + src.utf8ByteSize + 1 + moves src * 64 +
  match lex src with
  | .error _ => 0
  | .ok ts => 16*Native.Text.volume ts

def syntaxPrice (n : Nat) := lexRate n+n+1+limit n*64+16*(8*n)
theorem syntax_time (src : String) : syntaxCost src ≤ syntaxPrice src.utf8ByteSize := by
  have t := lexer src
  apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right t.1 _) _)
    (Nat.mul_le_mul_right _ (parser src).1))
  cases e : lex src with
  | error => exact Nat.zero_le _
  | ok ts => exact Nat.mul_le_mul_left _ (t.2 ts e).2

def parserCost (fee : Num.Q → Nat) (src : String) :=
  syntaxCost src +
  match lex src with
  | .error _ => 0
  | .ok ts => (ts.map (token fee)).sum

def byWidth (F B n : Nat) := syntaxPrice n + tokenPrice F 1*(B+1)*(8*n)
def parserPrice (F n : Nat) := byWidth F (8*n) n

theorem by_width {fee F} (h : Bit.FormatBound fee F) (src : String) (B : Nat)
    (b : ∀ ts, lex src = .ok ts → Short ts B) :
    parserCost fee src ≤ byWidth F B src.utf8ByteSize := by
  apply Nat.add_le_add (syntax_time _)
  cases e : lex src with
  | error => exact Nat.zero_le _
  | ok ts => exact Nat.le_trans (token_sum h ts (b ts e)) (Nat.mul_le_mul_left _ ((lexer src).2 ts e).2)

theorem parse_time {fee F} (h : Bit.FormatBound fee F) (src : String) :
    parserCost fee src ≤ parserPrice F src.utf8ByteSize :=
  by_width h src _ (fun ts e => all_short ((lexer src).2 ts e).2)

theorem syntax_linear : ∃ K, ∀ s, syntaxCost s ≤ K*(s.utf8ByteSize+1) := by
  have a : Work.Order (fun n => syntaxPrice n) 1 := by
    unfold syntaxPrice lexRate limit;prove_order;decide
  exact ⟨syntaxPrice 1,fun s => Nat.le_trans (syntax_time s) (by simpa using a s.utf8ByteSize)⟩

theorem bounded_decimal_linear (fee : Num.Q → Nat) (B : Nat) :
    ∃ K, ∀ s, (∀ ts, lex s = .ok ts → Short ts B) →
      parserCost fee s ≤ K*(s.utf8ByteSize+1) := by
  obtain ⟨F,h⟩ := Bit.format_bound fee
  have a : Work.Order (fun n => byWidth F B n) 1 := by
    unfold byWidth syntaxPrice lexRate limit;prove_order;decide
  exact ⟨byWidth F B 1,fun s b => Nat.le_trans (by_width h s B b) (by simpa using a s.utf8ByteSize)⟩

theorem parse_order (F) : Work.Order (fun n => parserPrice F n) 2 := by
  unfold parserPrice byWidth syntaxPrice lexRate limit
  prove_order
  decide

theorem parse_poly (F) : Work.Polynomial (fun n => parserPrice F n) := by
  unfold parserPrice byWidth syntaxPrice lexRate limit
  prove_poly

theorem parser_polynomial (fee : Num.Q → Nat) :
    ∃ P, Work.Polynomial P ∧ ∀ src, parserCost fee src ≤ P src.utf8ByteSize ∧
      Native.Text.Fits (parsedLimit src.utf8ByteSize) (parse src) := by
  obtain ⟨F,h⟩ := Bit.format_bound fee
  exact ⟨_,parse_poly F,fun src => ⟨parse_time h _,(parser src).2⟩⟩

#print axioms syntax_linear
#print axioms bounded_decimal_linear
#print axioms parse_order
#print axioms parser_polynomial
end Carry.Front
