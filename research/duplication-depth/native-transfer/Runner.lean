import FastPath
open Lean
def reply (line : String) : Json :=
  match Carry.Quick.replay line with
  | none => Json.mkObj [("rejected", .bool true)]
  | some (.error msg) => Json.mkObj [("error",.str msg)]
  | some (.ok v) => Json.mkObj [("value",.str (Native.render v))]

def serve : IO Unit := do
  let some path ← IO.getEnv "NFJ_REQUESTS" | throw (IO.userError "missing input")
  for line in (← IO.FS.lines path) do
    IO.println (reply line).compress

#eval serve
