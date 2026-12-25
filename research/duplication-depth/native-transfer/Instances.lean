import BitMeter
import DepthExamples
namespace Carry.Demo
open Bridge
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def twice := E.lam (.hi "$f") (.lam (.hi "$x") (.ap (.v "$f") (.ap (.v "$f") (.v "$x"))))
def inc := E.lam (.lo "x") (binary "+" (.v "x") (.lit "int" "1"))

def four : Bindings :=
  [("TWICE",twice),("INC",inc),("FOUR",.ap (.g "TWICE") (.g "TWICE"))]
def useFour := E.ap (.ap (.g "FOUR") (.g "INC")) (.lit "int" "0")

theorem matchFour : Aligned four useFour Depth.Four.src := by
  refine ⟨fun _ => 1, fun _ => Nat.one_ne_zero,?_⟩
  unfold four twice inc useFour Depth.Four.src
  refine Same.more ?_ ⟨rfl,by decide⟩ (.more ?_ ⟨rfl,by decide⟩ (.more ?_ ⟨rfl,by decide⟩ (.done ?_)))
  · intro σ
    refine Shape.lam .hi (by decide) ⟨rfl,by decide,by decide⟩
      (.lam .hi (by decide) ⟨rfl,by decide,by decide⟩ (.app (.var (by decide)) (.app (.var (by decide)) (.var (by decide)))))
  · intro σ
    refine Shape.lam .lo (by decide) ⟨rfl,by decide,by decide⟩ (.bin (op:="+") (by decide) (.var (by decide)) (.atom (by decide)))
  · intro σ; exact .app (.var (by decide)) (.var (by decide))
  · intro σ; exact .app (.app (.var (by decide)) (.var (by decide))) (.atom (by decide))

theorem four_cost : visits (Clock.run four useFour) ≤ calls (inputSize four useFour Depth.Four.src) 3 :=
  (native_transfer matchFour Depth.Four.accepted).2.1

def mapDefs : Bindings := [("TWICE",twice)]
def cells := E.ap (.ap (.ap (.g "TWICE") (.fn "Map")) inc)
  (arr [arr [.lit "int" "1",.lit "int" "2"],arr [.lit "int" "3",.lit "int" "4"]])
theorem matchCells : Aligned mapDefs cells Depth.Cells.src := by
  refine ⟨fun _ => 1, fun _ => Nat.one_ne_zero,?_⟩
  unfold mapDefs twice cells inc Depth.Cells.src
  refine Same.more ?_ ⟨rfl,by decide⟩ (.done ?_)
  · intro σ
    refine Shape.lam .hi (by decide) ⟨rfl,by decide,by decide⟩
      (.lam .hi (by decide) ⟨rfl,by decide,by decide⟩ (.app (.var (by decide)) (.app (.var (by decide)) (.var (by decide)))))
  · intro σ
    exact .app (.app (.app (.var (by decide)) (.prim (op:="Map") (by decide)))
      (.lam .lo (by decide) ⟨rfl,by decide,by decide⟩ (.bin (op:="+") (by decide) (.var (by decide)) (.atom (by decide)))))
      (.array (vs:=[arr [.lit "int" "1",.lit "int" "2"],arr [.lit "int" "3",.lit "int" "4"]])
        (.item (.array (vs:=[.lit "int" "1",.lit "int" "2"]) (.item (.atom (by decide)) (.item (.atom (by decide)) .nil)))
          (.item (.array (vs:=[.lit "int" "3",.lit "int" "4"]) (.item (.atom (by decide)) (.item (.atom (by decide)) .nil))) .nil)))

theorem cells_cost : visits (Clock.run mapDefs cells) ≤ calls (inputSize mapDefs cells Depth.Cells.src) 2 :=
  (native_transfer matchCells Depth.Cells.accepted).2.1

def compare (src : String) (ds : Bindings) (x : E) (expected : String) : IO Unit := do
  let .ok (defs,t) := Native.Text.parse src | throw (IO.userError "parse error")
  unless (defs == ds && t == x) do throw (IO.userError "different AST")
  let .ok v := Native.run defs t | throw (IO.userError "evaluation failed")
  let r := Clock.run defs t
  unless Native.render v == expected do throw (IO.userError (Native.render v))
  IO.println s!"{expected}   {visits r} events   {bill nodes r} total nodes   {bill bytes r} total bytes"

#eval compare "TWICE={$f:{$x:<$f> <$f> $x}}; INC={x:x+1}; FOUR=<TWICE> TWICE; <<FOUR> INC> 0"
  four useFour "4"
#eval compare "TWICE={$f:{$x:<$f> <$f> $x}}; <<<TWICE> Map> {x:x+1}> [[1,2],[3,4]]"
  mapDefs cells "[[2, 3], [4, 5]]"

#print axioms four_cost
#print axioms cells_cost
end Carry.Demo

namespace Carry.Demo
/-- These are executable regression checks, separate from the kernel proofs. -/
def regress : IO Unit := do
  let .fail xs msg := countedText "1 / 0" | throw (IO.userError "expected an error")
  unless msg == "division by zero" && xs.length == 6 do
    throw (IO.userError s!"unexpected failure {msg}, {xs.length} events")
  let .done ys (.lit "int" "1") := countedText "<If> [true, 1, 1 / 0]"
    | throw (IO.userError "If forced a rejected branch")
  unless ys.length == 4 do throw (IO.userError s!"If took {ys.length} events")
  let .done typed (.lit "int" "729") := countedText "let x=3*3 in (x*x)*x"
    | throw (IO.userError "unexpected product")
  let mul := binary "*" (.lit "int" "81") (.lit "int" "9")
  unless typed.contains mul && numberWidth (.lit "int" "81") false == 7 && scratch mul == 212 do
    throw (IO.userError "missing evaluated operands or wrong bit width")
  unless xs.contains (binary "/" (.lit "int" "1") (.lit "int" "0")) do
    throw (IO.userError "missing failing operands")
  for ending in ["\r","\n","\r\n"] do
    for n in [:65] do
      let body := String.join (List.replicate n "<{$x:[$x,$x]}>") ++ "0"
      let raw := "--" ++ ending ++ "{z:\n" ++ body ++ "\n--" ++ ending ++ "}\n"
      let .done [_] (.lam _ _) := countedText raw
        | throw (IO.userError s!"comment regression for n={n}")
  IO.println "Failure and lazy selection passed. All 195 comment cases took one event."
#eval regress
end Carry.Demo
