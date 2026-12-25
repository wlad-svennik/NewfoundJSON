import DegreeWork
import CheckTime
namespace Native.Text

def Small (ts : List String) (n : Nat) := ∀ t ∈ ts, t.utf8ByteSize ≤ n
def volume (ts : List String) := (ts.map (fun t => t.utf8ByteSize+1)).sum
def live (s : Scan) := 5*s.word.length + volume s.prior

theorem four (xs : List Char) : (String.mk xs).utf8ByteSize ≤ 4*xs.length := by
  change String.utf8ByteSize.go xs ≤ 4*xs.length
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    rw [String.utf8ByteSize.go,List.length_cons]
    have := c.utf8Size_le_four;omega

theorem flush_ok (s) : volume (flush s) ≤ live s ∧ (flush s).length ≤ s.prior.length+1 := by
  have h := four s.word.reverse
  rw [List.length_reverse] at h
  unfold flush live
  split
  · constructor <;> omega
  · rename_i k
    have l : 0 < s.word.length := by cases z : s.word <;> simp_all
    simp only [volume,List.map_cons,List.sum_cons,List.length_cons];omega

def flushTime (s : Scan) : Edit → Nat
  | .start .. | .punct .. => 5*s.word.length
  | _ => 0

theorem edit_ok {s z pos e} (step : edit s pos e = .ok z) :
    z.prior.length ≤ s.prior.length+2 ∧ live z ≤ live s+8 ∧
    flushTime s e + 5*z.word.length ≤ 5+5*s.word.length := by
  have p := flush_ok s
  cases e <;> simp only [edit,Except.ok.injEq] at step <;> try contradiction
  all_goals subst z
  · simp [live,flushTime]
  · simp [live,flushTime];omega
  · rename_i _ c
    cases c <;> simp [live,flushTime] at * <;> omega
  · rename_i c dbl
    have := c.utf8Size_le_four
    have z : (if dbl then String.mk [c,'='] else String.mk [c]).utf8ByteSize ≤ 5 := by
      cases dbl
      · change 0+c.utf8Size ≤ 5;omega
      · change 0+1+c.utf8Size ≤ 5;omega
    simp only [live,flushTime,volume,List.map_cons,List.sum_cons,List.length_cons,List.length_nil] at *
    omega

theorem reverse_sum (l : List Nat) : l.reverse.sum = l.sum := by
  induction l <;> simp [Duplication.sum_append,Nat.add_comm, *]

theorem finish_ok {s ts} (ok : finish s = .ok ts) :
    ts.length ≤ s.prior.length+1 ∧ volume ts ≤ live s := by
  have p := flush_ok s
  unfold finish at ok
  split at ok <;> try contradiction
  cases ok
  simp only [List.length_reverse,volume,List.map_reverse,reverse_sum] at *
  exact ⟨p.2,p.1⟩

/-- Each character is pushed once. Pay for reversing and encoding the
    buffered characters when the word is flushed, including at EOF. -/
def scanTime : List Char → Scan → Nat
  | [],s => 2+s.prior.length+5*s.word.length
  | c::cs,s =>
    let e := tick c (cs.headD '\x00') s.pos s.mode
    20+flushTime s e+match edit s (s.pos+c.utf8Size) e with
      | .error _ => 0
      | .ok t => scanTime cs t

theorem scan_ok (cs : List Char) (s : Scan) :
    scanTime cs s ≤ 27*cs.length+2+s.prior.length+5*s.word.length ∧
    ∀ ts, scan cs s = .ok ts →
      ts.length ≤ s.prior.length+2*cs.length+1 ∧ volume ts ≤ live s+8*cs.length := by
  induction cs generalizing s with
  | nil =>
    simp only [scan,scanTime,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact ⟨Nat.le_refl _,fun _ e => finish_ok e⟩
  | cons c cs ih =>
    simp only [scanTime,scan,List.length_cons]
    cases eq : edit s (s.pos+c.utf8Size) (tick c (cs.headD '\x00') s.pos s.mode) with
    | error =>
      constructor
      · cases tick c (cs.headD '\x00') s.pos s.mode <;> simp only [flushTime] <;> omega
      · intros;contradiction
    | ok t =>
      obtain ⟨l,q,f⟩ := edit_ok eq
      obtain ⟨time,valid⟩ := ih t
      dsimp only
      constructor
      · omega
      · intro ts e
        obtain ⟨m,w⟩ := valid ts e
        exact ⟨by omega,by omega⟩

def lexRate (n : Nat) := 27*n+2

theorem lexer (src : String) :
    scanTime src.toList {} ≤ lexRate src.utf8ByteSize ∧
    ∀ ts, lex src = .ok ts → ts.length ≤ 2*src.utf8ByteSize+1 ∧ volume ts ≤ 8*src.utf8ByteSize := by
  have t := scan_ok src.toList {}
  have l : src.toList.length ≤ src.utf8ByteSize := Carry.Bit.chars src
  simp only [List.length_nil,Nat.add_zero,Nat.zero_add,show live {} = 0 by rfl] at t
  constructor
  · unfold lexRate;omega
  · intro ts ok
    obtain ⟨r,b⟩ := t.2 ts ok
    exact ⟨by omega,by omega⟩
#print axioms lexer
end Native.Text
