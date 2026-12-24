/- Payload-level checks beyond the scalar abstraction in the original model. -/
import Engine
namespace Native
open Bridge

def ints (x y : String) := arr [.lit "int" x,.lit "int" y]

theorem read_int {a : Int} {x : String} (hx : x.toInt? = some a) :
    Num.number (.lit "int" x) = .ok {n := a} := by
  simp [Num.number,hx]
  rfl

theorem add_exact {a b : Int} {x y : String}
    (hx : x.toInt? = some a) (hy : y.toInt? = some b) :
    scalarEval "+" (ints x y) = .ok ("int",toString (a + b)) := by
  change Num.calculate "+" (.lit "int" x) (.lit "int" y) = _
  simp only [Num.calculate,read_int hx,read_int hy]
  change Except.ok ("int",toString (a * (1 : Nat) + b * (1 : Nat))) = _
  simp

theorem sub_exact {a b : Int} {x y : String}
    (hx : x.toInt? = some a) (hy : y.toInt? = some b) :
    scalarEval "-" (ints x y) = .ok ("int",toString (a - b)) := by
  change Num.calculate "-" (.lit "int" x) (.lit "int" y) = _
  simp only [Num.calculate,read_int hx,read_int hy]
  change Except.ok ("int",toString (a * (1 : Nat) - b * (1 : Nat))) = _
  simp

theorem mul_exact {a b : Int} {x y : String}
    (hx : x.toInt? = some a) (hy : y.toInt? = some b) :
    scalarEval "*" (ints x y) = .ok ("int",toString (a * b)) := by
  change Num.calculate "*" (.lit "int" x) (.lit "int" y) = _
  simp only [Num.calculate,read_int hx,read_int hy]
  rfl

theorem last_key_wins (left right : Fields) (k : String) (v : E)
    (h : ∀ entry ∈ right, entry.1 ≠ k) :
    findLast k (left ++ (k,v)::right) = some v := by
  have noneRight : findLast k right = none := by
    cases eq : findLast k right with
    | none => rfl
    | some w => exact absurd rfl (h _ (find_mem eq))
  induction left with
  | nil => simp [findLast,noneRight]
  | cons pair xs ih => simp [findLast,ih]

#print axioms add_exact
#print axioms sub_exact
#print axioms mul_exact
#print axioms last_key_wins
end Native
