import IndexedGenerate
open Lean Carry

/-- Both runs use Lean's interpreter. Parsing and validation are timed
    separately from proposal construction. -/
def bench (propose : String → Nat → Bridge.E → Request × Nat) : IO Unit := do
  let some root ← IO.getEnv "NFJ_BENCH_ROOT" | throw (IO.userError "set NFJ_BENCH_ROOT")
  let .ok corpus := Json.parse (← IO.FS.readFile (root ++ "/native/programs.json")) >>=
    fromJson? (α:=Array String) | throw (IO.userError "invalid corpus")
  IO.println "case depth calls ticks inference_ms verification_ms"
  for (i,d) in [(42,3),(43,3),(44,6),(45,6),(65,2),(66,2)] do
    let s := corpus[i]!
    let .ok (ds,x) := Native.Text.parse s | throw (IO.userError "syntax")
    let start ← IO.monoNanosNow
    let (r,b) := propose s d (Gen.wrap ds x)
    let mid ← IO.monoNanosNow
    let ok := (Front.validate r).isSome
    let stop ← IO.monoNanosNow
    unless ok do throw (IO.userError s!"rejected case {i}")
    IO.println s!"{i} {d} {r.evidence.answers.length} {b} {(mid-start)/1000000} {(stop-mid)/1000000}"
    (← IO.getStdout).flush

def benchmark : IO Unit := do
  if (← IO.getEnv "NFJ_BENCH_ROOT").isSome then
    if (← IO.getEnv "NFJ_REFERENCE") == some "1" then
      bench Gen.proposeTree
    else
      bench Gen.Indexed.proposeTree

#eval benchmark
