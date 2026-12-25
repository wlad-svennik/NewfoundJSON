import FrontBill

namespace Native.Text

/- Reference buffer from the preceding release. The token classification
    and grammar functions are shared by both implementations. -/
namespace Forward
structure Scan where
  mode : Mode := .idle
  word : String := ""
  prior : List String := []
  pos : Nat := 0

def flush (s : Scan) := if s.word.isEmpty then s.prior else s.word::s.prior

def edit (s : Scan) (pos : Nat) : Edit → Except String Scan
  | .keep m => .ok {s with mode := m, pos}
  | .push m c => .ok ⟨m,s.word.push c,s.prior,pos⟩
  | .start m c => .ok ⟨m,String.mk c.toList,flush s,pos⟩
  | .punct c dbl =>
    let t := if dbl then String.mk [c,'='] else String.mk [c]
    .ok ⟨if dbl then .skip else .idle,"",t::flush s,pos⟩
  | .bad msg => .error msg

def finish (s : Scan) : Except String (List String) :=
  match s.mode with
  | .dot => .error "missing fractional part"
  | .exp | .sign => .error "missing exponent"
  | .quoted => .error "unterminated string"
  | .escape => .error "missing escape"
  | .hex .. => .error "incomplete Unicode escape"
  | .lowSlash _ | .lowU _ => .error "missing low surrogate"
  | _ => .ok (flush s).reverse

def scan : List Char → Scan → Except String (List String)
  | [],s => finish s
  | c::cs,s =>
    match edit s (s.pos+c.utf8Size) (tick c (cs.headD '\x00') s.pos s.mode) with
    | .error msg => .error msg
    | .ok s' => scan cs s'

def lex (src : String) := scan src.toList {}
end Forward

def forward (s : Scan) : Forward.Scan :=
  ⟨s.mode,String.mk s.word.reverse,s.prior,s.pos⟩

theorem flush_exact (s : Scan) : Forward.flush (forward s) = flush s := by
  simp only [Forward.flush,forward,flush]
  cases s.word with
  | nil => rfl
  | cons c cs =>
    have h := Carry.Bit.chars (String.mk (c::cs).reverse)
    change (c::cs).reverse.length ≤ _ at h
    rw [List.length_reverse,List.length_cons] at h
    have e : (String.mk (c::cs).reverse).isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      intro z
      have t : (String.mk (c::cs).reverse).endPos = 0 := beq_iff_eq.mp z
      have b : (String.mk (c::cs).reverse).utf8ByteSize = 0 := congrArg String.Pos.byteIdx t
      omega
    rw [e]
    rfl

theorem edit_exact (s pos e) :
    Forward.edit (forward s) pos e = Except.map forward (edit s pos e) := by
  cases e with
  | start m a =>
    simp only [Forward.edit,edit,Except.map,flush_exact]
    cases a <;> rfl
  | punct c double =>
    simp only [Forward.edit,edit,Except.map,flush_exact]
    rfl
  | push m c =>
    simp only [Forward.edit,edit,Except.map,forward,List.reverse_cons]
    rfl
  | _ => rfl

theorem finish_exact (s) : Forward.finish (forward s) = finish s := by
  unfold Forward.finish finish
  rw [flush_exact]
  rfl

theorem scan_exact (cs s) : Forward.scan cs (forward s) = scan cs s := by
  induction cs generalizing s with
  | nil => exact finish_exact _
  | cons c cs ih =>
    rw [Forward.scan,scan,edit_exact]
    have a : (forward s).pos = s.pos := rfl
    have b : (forward s).mode = s.mode := rfl
    rw [a,b]
    cases edit s (s.pos+c.utf8Size) (tick c (cs.headD '\x00') s.pos s.mode) with
    | error => rfl
    | ok t => exact ih t

theorem lex_exact (s) : Forward.lex s = lex s := scan_exact _ {}
theorem parse_exact (s : String) :
    (do let ts ← Forward.lex s; (program ts).1) = parse s := by
  rw [lex_exact]
  rfl

#print axioms lex_exact
#print axioms parse_exact

end Native.Text

namespace Carry.Front
open Native.Text
def squares (ts : List String) :=
  (ts.map fun t => if decimal t then (t.utf8ByteSize+1)^2 else 0).sum

theorem float_sum {fee F} (h : Bit.FormatBound fee F) (ts) :
    (ts.map (token fee)).sum ≤ tokenPrice F 1*squares ts := by
  induction ts with
  | nil => simp [squares]
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,show squares (t::ts) =
      (if decimal t then (t.utf8ByteSize+1)^2 else 0)+squares ts from rfl,Nat.mul_add]
    apply Nat.add_le_add _ ih
    by_cases d : decimal t = true
    · rw [if_pos d]
      have z := token_sum h [t] (B:=t.utf8ByteSize) (by simp [Short])
      simpa only [Native.Text.volume,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,Nat.pow_two,Nat.mul_assoc] using z
    · simp [token,d]

def extraDigits (s : String) :=
  match lex s with
  | .error _ => 0
  | .ok ts => squares ts

theorem per_literal (fee : Bridge.Num.Q → Nat) :
    ∃ K, ∀ s, parserCost fee s ≤ K*(s.utf8ByteSize+1+extraDigits s) := by
  obtain ⟨C,c⟩ := syntax_linear
  obtain ⟨F,h⟩ := Bit.format_bound fee
  refine ⟨C+tokenPrice F 1,fun s => ?_⟩
  rw [Nat.mul_add]
  apply Nat.add_le_add (Nat.le_trans (c s) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  unfold extraDigits
  cases lex s with
  | error => exact Nat.zero_le _
  | ok ts => exact Nat.le_trans (float_sum h ts) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
#print axioms per_literal
end Carry.Front
