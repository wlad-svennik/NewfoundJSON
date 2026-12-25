import Fold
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

/-- Input is transported as JSON data only. Negative numeric literals are
    applications of neg in the native parser. No other calls are admitted. -/
def literal : E → Bool
  | .lit .. | .nil => true
  | .cell _ x y => literal x && literal y
  | .obj f => literal f
  | .ap (.fn "neg") (.lit k _) => k == "int" || k == "float"
  | _ => false

def dataValue (e : E) : Except String E := do
  if !literal e then throw "input must be JSON data"
  if pureJSON e then return e
  Native.run [] e

def readData (s : String) : Except String E := do
  let ([],e) ← Text.parse s | throw "expected JSON data"
  dataValue e

/-- Compatibility with the original three-element checked form and its
    accounting. Ordinary curried Fold uses the same path as Map below. -/
def prepareFold (schema : S) (args : E) (fuel : Nat) : Except String Fold.Plan := do
  let .many n item := schema | throw "Fold needs an array schema with maxItems"
  if n.val > 4096 then throw "Fold planning limit is 4096 items"
  let .cell none step (.cell none seed (.cell none (.g "INPUT") .nil)) := args
    | throw "expected <Fold> [{acc: {item: body}}, seed, INPUT]"
  let .lam (.lo _) (.lam (.lo _) _) := step
    | throw "Fold needs two curried low binders"
  if !accepts noNames [] step then throw "Fold step must be closed and stratified"
  Purity.check [] step
  let value ← dataValue seed
  if h : pureJSON value = true then
    match ok : Fold.analyse fuel (code (fun _ => .hole) step) item n.val (Fold.initial value) with
    | none => throw "Fold uncertified: unsupported step, analysis depth or excessive growth"
    | some b => return ⟨fuel,step,value,item,n.val,b,h,ok⟩
  else throw "Fold seed must be JSON data"

inductive Checked where
  | plain (p : Plan)
  | metered (p : Cost.Plan)
  | fold (p : Fold.Plan)

/-- Fold scans a particular schema's finite prefix lengths. Do not expose
    a mixed formula whose other terms still contain adjustable parameters. -/
def usesFold : E → Bool
  | .fn "Fold" => true
  | .ref _ t | .lam _ t | .obj t => usesFold t
  | .ap a b | .cell _ a b => usesFold a || usesFold b
  | _ => false

def reportBound (p : Plan) (b : B) : B :=
  if usesFold p.term || p.defs.any (fun d => usesFold d.2) then .num b.val else b

theorem reportBound_value (p : Plan) (b : B) : (reportBound p b).val = b.val := by
  unfold reportBound
  split <;> rfl

def Checked.bounds : Checked → B × Option B
  | .plain p => (reportBound p p.bound,none)
  | .metered p => (reportBound p.size p.size.bound,some (reportBound p.size p.bound))
  | .fold p => (.num p.budget.bytes,some (.num p.budget.work))

structure Request where
  plan : Checked
  limit : Option Nat
  work : Bool
  workLimit : Option Nat
  session : Bool

def request (line : String) : Except String Request := do
  let j ← Json.parse line
  let s ← decode 128 (← j.getObjVal? "schema")
  let src ← j.getObjValAs? String "program"
  let fuel ← j.getObjValAs? Nat "fuel"
  let quota ← j.getObjValAs? (Option Nat) "limit"
  let work ← ((j.getObjVal? "work").toOption.getD (.bool false)).getBool?
  let cap ← Lean.fromJson? (α := Option Nat) ((j.getObjVal? "workLimit").toOption.getD .null)
  let session ← ((j.getObjVal? "session").toOption.getD (.bool false)).getBool?
  let metered := work || cap.isSome
  let (ds,t) ← Text.parse src
  let plan ← match ds,t with
    | [], .ap (.fn "Fold") args@(.cell none _ (.cell none _ (.cell none _ .nil))) =>
      Checked.fold <$> prepareFold s args fuel
    | _, _ => do
      let p ← prepareParsed s ds t fuel
      if metered then Checked.metered <$> Cost.certify p fuel else pure (.plain p)
  return ⟨plan,quota,metered,cap,session⟩

def result (r : Cost.R) (work : Bool) : Except String String :=
  match r.result with
  | none => .error "unexpected meter exhaustion"
  | some (.error msg) => .error s!"{msg} ({r.work} work units)"
  | some (.ok v) => .ok ((if work then toString r.work ++ "\t" else "") ++ render v false)

def Request.run (req : Request) (line : String) : Except String String := do
  let x ← readData line
  match req.plan with
  | .plain p => p.run x
  | .metered p => result (p.execute x) true
  | .fold p => result (p.execute x) req.work

def serve : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let req := request (← stdin.getLine)
  if let .error msg := req then IO.eprintln msg; return 2
  let .ok info := req | return 2
  let (bytes,units) := info.plan.bounds
  let payOK := info.limit.all fun n => decide (bytes.val ≤ n)
  let workOK := info.workLimit.all fun n => units.any fun b => decide (b.val ≤ n)
  let pass := payOK && workOK
  let extra := match units with
    | none => []
    | some w => if !info.work then [] else
        [("workBound",toJson w.val), ("workFormula",formula w),
         ("workAdmitted",toJson workOK), ("bytesAdmitted",toJson payOK)]
  stdout.putStrLn (Json.mkObj (extra ++ [("bound",toJson bytes.val), ("formula",formula bytes),
    ("admitted",toJson pass)])).compress
  stdout.flush
  if !pass then return 1
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match info.run line with
    | .ok payload => stdout.putStrLn payload
    | .error msg =>
      -- Session errors occupy exactly one line. Batch mode still stops.
      if info.session then stdout.putStrLn ("!" ++ (Json.str msg).compress)
      else IO.eprintln msg; return 2
    stdout.flush
  return 0
end Wire.CLI

def main : IO UInt32 := Wire.CLI.serve
