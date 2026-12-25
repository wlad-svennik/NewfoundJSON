import TextWork
namespace Carry.Work
open Bridge Native

/-- Count the full length of both operands on each append. Intermediate
    buffers never shrink. Each local copying charge therefore fits in
    the final length plus one. -/
structure Buffer where
  str : String
  ops : Nat
  time : Nat
  safe : time ≤ ops*(1+str.utf8ByteSize)

def leaf (s : String) : Buffer := ⟨s,1,1,by simp⟩
def join (a b : Buffer) : Buffer :=
  ⟨a.str++b.str,a.ops+b.ops+1,a.time+b.time+(1+(a.str++b.str).utf8ByteSize), by
    rw [catBytes,Nat.add_mul,Nat.one_mul,Nat.add_mul]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.le_trans a.safe (Nat.mul_le_mul_left _ (by omega)))
      (Nat.le_trans b.safe (Nat.mul_le_mul_left _ (by omega)))) _⟩

def padding (d : Nat) : Buffer :=
  ⟨pad d,5+4*d,5+4*d,Nat.le_mul_of_pos_right _ (by omega)⟩

/-- At most two fixed-size hexadecimal escape sequences per Unicode
    scalar. Charge each one for copying the updated prefix. -/
def escapedChar (a : Buffer) (c : Char) : Buffer :=
  match c with
  | '"' => join a (leaf "\\\"")
  | '\\' => join a (leaf "\\\\")
  | '\n' => join a (leaf "\\n")
  | '\r' => join a (leaf "\\r")
  | '\t' => join a (leaf "\\t")
  | '\x08' => join a (leaf "\\b")
  | '\x0c' => join a (leaf "\\f")
  | _ =>
    let n := c.toNat
    let hexPart := fun k => leaf (hex "" k)
    if n >= 65536 then join (join a (hexPart (0xd800+(n-65536)/1024))) (hexPart (0xdc00+n%1024))
    else if n < 32 || n >= 127 then join a (hexPart n)
    else join a (leaf (String.mk [c]))

theorem hex_join (s : String) (k : Nat) : s ++ hex "" k = hex s k := by
  simp only [hex,List.foldl_cons,List.foldl_nil]
  have pushed (v : String) (c : Char) : s ++ v.push c = (s++v).push c := by
    change s ++ (v ++ String.mk [c]) = (s ++ v) ++ String.mk [c]
    rw [String.append_assoc]
  simp only [pushed,String.empty_append]

def escaped (s : String) := join (s.foldl escapedChar (leaf "\"")) (leaf "\"")

theorem fold_ops (s : String) (i j : String.Pos) (a : Buffer) :
    (String.foldlAux escapedChar s j i a).ops ≤ a.ops + 4*(j.byteIdx-i.byteIdx) := by
  rw [String.foldlAux.eq_1]
  split
  · rename_i h
    change i.byteIdx < j.byteIdx at h
    have := String.lt_next s i
    have t : (escapedChar a (s.get i)).ops ≤ a.ops+4 := by
      unfold escapedChar
      split <;> simp only [leaf,join,apply_ite Buffer.ops] <;> repeat' first | omega | split | simp only [leaf,join]
    exact Nat.le_trans (fold_ops s (s.next i) j (escapedChar a (s.get i))) (by omega)
  · omega
termination_by j.byteIdx-i.byteIdx
decreasing_by have := String.lt_next s i;omega

theorem fold_str (s : String) (i j : String.Pos) (a : Buffer)
    (f : String → Char → String) (step : ∀ a c, (escapedChar a c).str = f a.str c) :
    (String.foldlAux escapedChar s j i a).str = String.foldlAux f s j i a.str := by
  rw [String.foldlAux.eq_1,String.foldlAux.eq_1 f]
  split
  · rename_i h; change i.byteIdx < j.byteIdx at h; rw [fold_str s (s.next i) j (escapedChar a (s.get i)) f step,step]
  · rfl
termination_by j.byteIdx-i.byteIdx
decreasing_by have := String.lt_next s i;omega

theorem escaped_ok (s) : (escaped s).str = quote s ∧ (escaped s).ops ≤ 3+4*s.utf8ByteSize := by
  unfold escaped quote String.foldl
  constructor
  · simp only [join,leaf]
    refine congrArg (fun t : String => t.push '"') (fold_str s 0 s.endPos (leaf "\"") _ ?_)
    intro a c
    simp only [escapedChar]
    split <;> first | rfl | skip
    repeat' first | contradiction | rfl | split | simp only [join,leaf,hex_join]
  · have t := fold_ops s 0 s.endPos (leaf "\"")
    change _ ≤ 1 + 4*(s.utf8ByteSize-0) at t
    simp only [join,leaf] at *
    omega

def pat : P → Bool → Buffer
  | .hi x,_ | .lo x,_ => leaf x
  | .nil,inside => leaf (if inside then "" else "[]")
  | .cons x xs,inside =>
    let s := join (pat x false) (match xs with
      | .nil => leaf ""
      | _ => join (leaf ", ") (pat xs true))
    if inside then s else join (join (leaf "[") s) (leaf "]")

theorem pat_ok (p inside) : (pat p inside).str = fmtPattern p inside ∧
    (pat p inside).ops ≤ 8*pins p := by
  induction p generalizing inside with
  | hi | lo | nil => simp [pat,fmtPattern,leaf,pins]
  | cons a b ih ik =>
    obtain ⟨ea,ba⟩ := ih false
    obtain ⟨eb,bb⟩ := ik true
    cases inside <;> cases b <;> rw [@pat.eq_def _ _,@fmtPattern.eq_def _ _] <;>
      simp only [join,leaf,ea,eb,if_true,Bool.false_eq_true,if_false,pins,true_and] at * <;> omega

#print axioms escaped_ok
end Carry.Work
