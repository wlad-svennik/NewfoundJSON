import NativeWork
import Lean.Data.Json

open Wire Bridge Native
open Lean (Json toJson)
namespace Wire.CLI

/-- The host sends a compact, ordered description of a closed record tree.
    Limits in this format are the limits actually enforced by Plan.run. -/
def decode : Nat → Json → Except String S
  | 0, _ => .error "schema nesting exceeds decoder limit"
  | n+1, j => do
    match (← j.getArr?).toList with
    | [.str "bytes", .str name, lim] => return .cap (.param name (← lim.getNat?))
    | [.str "atom", .str name, .bool integer, lim] =>
      return .atom integer (.param name (← lim.getNat?))
    | [.str "fixed", lim] => return .atom false (.num (← lim.getNat?))
    | [.str "array", .str name, lim, item] =>
      return .many (.param name (← lim.getNat?)) (← decode n item)
    | [.str "object", .arr pairs] =>
      let mut fs := S.nil
      for pair in pairs.toList.reverse do
        let [.str k, val] := (← pair.getArr?).toList | throw "bad field descriptor"
        fs := .cell (some k) (← decode n val) fs
      return .obj fs
    | _ => throw "bad schema descriptor"

def formula : B → Json
  | .num n => toJson n
  | .param s n => .arr #[.str "param",.str s,toJson n]
  | .plus x y => .arr #[.str "+", formula x,formula y]
  | .times x y => .arr #[.str "*", formula x,formula y]
  | .peak x y => .arr #[.str "max", formula x,formula y]

structure Request where
  plan : Plan
  limit : Option Nat
  work : Option Cost.Plan
  workLimit : Option Nat

def request (line : String) : Except String Request := do
  let j ← Json.parse line
  let s ← decode 128 (← j.getObjVal? "schema")
  let src ← j.getObjValAs? String "program"
  let fuel ← j.getObjValAs? Nat "fuel"
  let quota ← j.getObjValAs? (Option Nat) "limit"
  let p ← prepare s src fuel
  let work ← ((j.getObjVal? "work").toOption.getD (.bool false)).getBool?
  let cap ← Lean.fromJson? (α := Option Nat) ((j.getObjVal? "workLimit").toOption.getD .null)
  let meter ← if work || cap.isSome then some <$> Cost.certify p fuel else pure none
  return ⟨p,quota,meter,cap⟩

/-- Input is transported as JSON data only. Negative numeric literals are
    applications of neg in the native parser. No other calls are admitted. -/
def literal : E → Bool
  | .lit .. | .nil => true
  | .cell _ x y => literal x && literal y
  | .obj f => literal f
  | .ap (.fn "neg") (.lit k _) => k == "int" || k == "float"
  | _ => false

def readData (s : String) : Except String E := do
  let ([],e) ← Text.parse s | throw "expected JSON data"
  if !literal e then throw "input must be JSON data"
  if pureJSON e then return e
  Native.run [] e

def serve : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let req := request (← stdin.getLine)
  if let .error msg := req then IO.eprintln msg; return 2
  let .ok info := req | return 2
  let p := info.plan
  let payOK := info.limit.all p.admit
  let workOK := info.work.all fun w => info.workLimit.all w.admit
  let pass := payOK && workOK
  let extra := match info.work with
    | none => []
    | some w => [("workBound",toJson w.bound.val), ("workFormula",formula w.bound),
        ("workAdmitted",toJson workOK), ("bytesAdmitted",toJson payOK)]
  stdout.putStrLn (Json.mkObj (extra ++ [("bound",toJson p.bound.val), ("formula",formula p.bound),
    ("admitted",toJson pass)])).compress
  stdout.flush
  if !pass then return 1
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let parsed := readData line
    if let .error msg := parsed then IO.eprintln msg; return 2
    let .ok x := parsed | return 2
    match info.work with
    | none =>
      match p.run x with
      | .ok payload => stdout.putStrLn payload
      | .error msg => IO.eprintln msg; return 2
    | some w =>
      let receipt := w.execute x
      match receipt.result with
      | none => IO.eprintln "unexpected meter exhaustion"; return 2
      | some (.error msg) => IO.eprintln s!"{msg} ({receipt.work} work units)"; return 2
      | some (.ok v) => stdout.putStrLn (toString receipt.work ++ "\t" ++ render v false)
    stdout.flush
  return 0
end Wire.CLI

def main : IO UInt32 := Wire.CLI.serve
