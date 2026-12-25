import DecimalLoop
import LinkWork
import Operations
namespace Carry.Work
open Bridge

/-- Each iteration inspects at most two Unicode scalar values. -/
def lex : List Char → List Char → Bool × Bool × Nat
  | [],[] => (true,false,1)
  | [],_::_ => (false,true,1)
  | _::_,[] => (false,false,1)
  | a::xs,b::ys =>
    if a=b then
      let t := lex xs ys
      (t.1,t.2.1,t.2.2+1)
    else (false,decide (a < b),1)

theorem lex_ok (xs ys : List Char) :
    (lex xs ys).1 = decide (xs=ys) ∧ (lex xs ys).2.1 = decide (xs<ys) ∧
    (lex xs ys).2.2 ≤ 1+xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lex,List.not_lt_nil,List.nil_lt_cons]
  | cons a xs ih =>
    cases ys with
    | nil => simp [lex,List.not_lt_nil]
    | cons b ys =>
      have t := ih ys
      by_cases h : a = b
      · subst b
        simp only [lex,if_pos rfl,List.cons.injEq,List.cons_lt_cons_iff,
          Char.lt_irrefl,false_or,true_and,List.length_cons,t.1,t.2.1]
        have := t.2.2
        simp;omega
      · simp [lex,h,List.cons_lt_cons_iff]

theorem compare_ok (x y : String) :
    (lex y.data x.data).1 = decide (x=y) ∧
    (!(lex y.data x.data).2.1) = decide (x ≤ y) ∧
    (lex y.data x.data).2.2 ≤ 1+len x+len y := by
  have t := lex_ok y.data x.data
  rw [t.1,t.2.1]
  refine ⟨?_,?_,?_⟩
  · cases x;cases y;simp [eq_comm]
  · change (!decide (y.data < x.data)) = decide (¬ y < x)
    by_cases u : y.data < x.data <;> simp [String.lt_iff,u]
  · have u : y.data.length ≤ len y := Bit.chars y
    have := t.2.2;omega

/-- Complete scans also account for array/table recognition beneath an
    object tag or fallback, comparisons against fixed opcodes and tag
    strings, and a constant number of traversals to build a result spine. -/
def scanTime : E → Nat
  | .ref z t => 1+len z+scanTime t
  | .obj t => 1+scanTime t
  | .lam p t => 1+space p+scanTime t
  | .cell k x y => 1+keyWidth k+scanTime x+scanTime y
  | .ap x y => 1+scanTime x+scanTime y
  | .v z | .g z | .fn z => 1+len z
  | .lit s t => 1+len s+len t
  | .nil => 1

theorem scan_time (x : E) : scanTime x = bytes x := by
  induction x <;> simp only [scanTime,space,bytes,content,nodes,len] at * <;> omega

/-- Bound a streaming printer with persistent buffers. A character step
    may copy its entire current prefix. The charge is taken in bytes. -/
def emitCost (s : String) : Nat :=
  (s.toList.foldl (fun t c => (t.1+c.utf8Size,t.2+t.1+c.utf8Size+1))
    ((0,0) : Nat × Nat)).2

theorem emit_time (s : String) {b} (h : s.utf8ByteSize ≤ b) :
    emitCost s ≤ (b+1)*b := by
  let step := fun (t : Nat × Nat) (c : Char) => (t.1+c.utf8Size,t.2+t.1+c.utf8Size+1)
  have aux (xs : List Char) (i j : Nat) (le : i+String.utf8ByteSize.go xs ≤ b) :
      (xs.foldl step (i,j)).2 ≤ j+(b+1)*xs.length := by
    induction xs generalizing i j with
    | nil => simp
    | cons c xs ih =>
      rw [String.utf8ByteSize.go] at le
      have z := ih (i+c.utf8Size) (j+i+c.utf8Size+1) (by omega)
      rw [List.foldl_cons,List.length_cons,Nat.mul_succ]
      exact Nat.le_trans z (by omega)
  have t := aux s.toList 0 0 (by rw [Nat.zero_add];exact h)
  rw [Nat.zero_add] at t
  exact Nat.le_trans t (Nat.mul_le_mul_left _ (Nat.le_trans (Bit.chars s) h))
#print axioms compare_ok
end Carry.Work
