import MinimumDepth
open Lean Carry

namespace Carry.CLI

def response (a : Option (Except String Bridge.E)) : Json :=
  match a with
  | none => Json.mkObj [("rejected", .bool true)]
  | some (.error msg) => Json.mkObj [("error",.str msg)]
  | some (.ok v) => Json.mkObj [("value",.str (Native.render v))]

inductive Mode where
  | run | check | infer

def fromText (line : String) (mode : Mode) : Json :=
  match Json.parse line >>= fromJson? (α:=Nat × String) with
  | .error _ => Json.mkObj [("rejected",.bool true)]
  | .ok (d,text) =>
    match mode with
    | .run => response (Quick.run text d)
    | .check => Json.mkObj [("certified", .bool (Quick.generate text d).isSome)]
    | .infer =>
      match Quick.minimum text d with
      | some k => Json.mkObj [("minimum", toJson k)]
      | none => Json.mkObj [("rejected", .bool true)]

/-- Keep the executable alive across requests. No cross-request caches. -/
def stream (mode : Mode) : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    out.putStrLn (fromText line mode).compress
    out.flush

def serve (fromSource : Bool) (path : String) : IO Unit := do
  for line in (← IO.FS.lines path) do
    if fromSource then
      let .ok (d,text) := Json.parse line >>= fromJson? (α:=Nat × String)
        | throw (IO.userError "expected [depth, source]")
      IO.println (response (Quick.run text d)).compress
    else
      IO.println (response (Quick.replay line)).compress

/-- Start at the source string. Force proposal construction before reading
    the intermediate clock. The second interval includes the gate's parse.
    Do not evaluate the submitted program in this benchmark. -/
@[noinline] def sample (baseline : Bool) (src : String) (d : Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let some req := (if baseline then Gen.Indexed.propose src d else Quick.propose src d)
    | throw (IO.userError "parse refused")
  let mid ← IO.monoNanosNow
  let accepted := (if baseline then Front.validate req else FastCheck.validate req).isSome
  unless accepted do throw (IO.userError "proposal refused")
  let stop ← IO.monoNanosNow
  return (mid-start,stop-mid)

def measureCases (baseline : Bool) (path reps : String) : IO Unit := do
  let some n := reps.toNat? | throw (IO.userError "expected repetition count")
  if n == 0 then throw (IO.userError "expected positive repetition count")
  for line in (← IO.FS.lines path) do
    let .ok (i,d,text) := Json.parse line >>= fromJson? (α:=Nat × Nat × String)
      | throw (IO.userError "expected [index, [depth, source]]")
    for _ in [:2] do discard (sample baseline text d)
    for _ in [:n] do
      let (a,b) ← sample baseline text d
      IO.println s!"{i} {d} {a} {b}"

def defaultDepth : Nat := 6

def usageText := s!"Usage: nfj-depth [--infer] [-d DEPTH] (FILE | -e SOURCE)\nMaximum duplication depth defaults to {defaultDepth}.\n--infer prints the minimum accepted depth without evaluation."

def single (inferOnly : Bool) (k : Nat) (text : String) : IO UInt32 := do
  if inferOnly then
    let some d := Quick.minimum text k
      | IO.eprintln s!"Rejected by the Lean checker at all depths up to {k}"; return 1
    IO.println d
    return 0
  match Quick.run text k with
  | none => IO.eprintln "Rejected by the Lean checker"; return 1
  | some (.error msg) => IO.eprintln ("NewfoundJSON: " ++ msg); return 1
  | some (.ok v) => IO.println (Native.render v); return 0

def runInput (inferOnly : Bool) (k : Nat) (args : List String) : IO UInt32 := do
  match args with
  | ["-e",src] => return ← single inferOnly k src
  | [path] =>
    if !path.startsWith "-" then return ← single inferOnly k (← IO.FS.readFile path)
  | _ => pure ()
  IO.eprintln usageText
  return 2

def command (args : List String) : IO UInt32 := do
  let (inferOnly, rest) := match args with
    | "--infer" :: rest => (true, rest)
    | _ => (false, args)
  match rest with
  | "-d" :: d :: tail | "--depth" :: d :: tail =>
    let some k := d.toNat? | throw (IO.userError "expected a nonnegative depth")
    match inferOnly, tail with
    | false, "--infer" :: input => runInput true k input
    | _, _ => runInput inferOnly k tail
  | _ => runInput inferOnly defaultDepth rest

end Carry.CLI

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--stream"] => CLI.stream .run
    | ["--check-stream"] => CLI.stream .check
    | ["--infer-stream"] => CLI.stream .infer
    | ["--source",path] => CLI.serve true path
    | ["--certificates",path] => CLI.serve false path
    | ["--benchmark",path,n] => CLI.measureCases false path n
    | ["--baseline",path,n] => CLI.measureCases true path n
    | ["-h"] | ["--help"] => IO.println CLI.usageText
    | _ => return ← CLI.command args
    return 0
  catch err =>
    IO.eprintln (toString err)
    return 2
