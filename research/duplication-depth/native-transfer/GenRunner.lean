import FastPath
open Lean

def generatedReply (d : Nat) (text : String) : Json :=
  match Carry.Quick.run text d with
  | none => Json.mkObj [("rejected", .bool true)]
  | some (.error msg) => Json.mkObj [("error",.str msg)]
  | some (.ok v) => Json.mkObj [("value",.str (Native.render v))]

def genServe : IO Unit := do
  let some file ← IO.getEnv "NFJ_GEN_INPUT" | throw (IO.userError "missing input")
  for line in (← IO.FS.lines file) do
    let .ok (d,text) := (Json.parse line >>= fromJson? (α:=Nat × String))
      | throw (IO.userError "expected [depth, source]")
    IO.println (generatedReply d text).compress

#eval genServe
