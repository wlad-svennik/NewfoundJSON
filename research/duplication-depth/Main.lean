import Replay
open Depth

def main (args : List String) : IO UInt32 := do
  let input ← IO.getStdin
  let mut failed := false
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match decode line with
    | .error e =>
      IO.println ("DECODE " ++ e.take 180)
      failed := true
    | .ok r =>
      if check r.source r.depth r.evidence then
        IO.println s!"VERIFIED d={r.depth} size={r.source.size}"
      else
        failed := true
        if args.contains "explain" then
          IO.println s!"REJECTED {diagnose r}"
        else IO.println "REJECTED"
  return if failed then 1 else 0
