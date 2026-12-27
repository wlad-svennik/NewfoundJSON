import Main
import LayoutProof
import Paste
import Format

namespace Native.Layout
open Bridge NewfoundJSON.Language

def evalTabs (src : String) : Except String E :=
  match checkSource src with
  | .error msg => .error msg
  | .ok (_,ds,t) =>
    match Purity.check ds t with
    | .error msg => .error msg
    | .ok () => Flatten.run ds t

theorem evalTabs_sound {src v} (h : evalTabs src = .ok v) :
    ∃ ds t, WellScoped src ds t ∧ Flatten.placed ds t = true ∧
      Flatten.Semantics ds t v ∧
      Terminates (erase nilEnv v) := by
  unfold evalTabs at h
  split at h
  · contradiction
  · rename_i ts ds t ok
    split at h
    · contradiction
    · have hScope := checkSource_iff.mp ok
      exact ⟨ds, t, ⟨⟨ts,hScope.1⟩,hScope.2⟩, (Flatten.run_sound h).2⟩

/-- Export before name resolution so a host can supply INPUT. Verify the
    spelling against the ordinary lexer, including decoded JSON escapes. -/
def exportTokens (ts : Tokens) : Except String String := do
  let s := String.intercalate " " (ts.map fun t =>
    if t.startsWith "\"" then quote (t.drop 1) else t)
  let check ← Text.lex s
  if check != ts then throw "layout expansion did not round-trip"
  return s

def translate (src : String) : Except String String :=
  match readProgram src with
  | .error msg => .error msg
  | .ok (ts,ds,t) =>
    if Flatten.placed ds t then exportTokens ts else .error Flatten.placementError

/-- A scope-only round trip is available even for programs that would fail
    a later static test. The CLI also checks placement before export. -/
def toTabs (src : String) (checkPlacement : Bool := false) : Except String String :=
  match Text.parse src with
  | .error msg => .error msg
  | .ok (ds,e) =>
    if checkPlacement && !Flatten.placed ds e then .error Flatten.placementError
    else if accepts noNames ds e then .ok (TabRows.write src)
    else .error "unbound name, duplicate binding or level mismatch"

/-- Preview even an unfinished file. Preserve real tab characters when the
    reader copies code out of the page, and never interpret source as HTML. -/
def preview (src : String) : String :=
  let rows := ((src.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n"
  let showRow := fun (s : String) =>
    let n := (s.toList.takeWhile (· == '\t')).length
    let escaped := (((s.drop n).replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"
    String.join (List.replicate n "<span>\t</span>") ++ escaped
  "<!doctype html><meta charset=\"utf-8\"><title>NewfoundJSON</title>" ++
    "<style>:root{color-scheme:light dark}pre{tab-size:4;font:16px/1.55 monospace;margin:2em}" ++
    "span{display:inline-block;width:4ch;background:rgb(70 150 245 / 16%)}" ++
    "span+span{box-shadow:inset 1px 0 rgb(70 150 245 / 24%)}</style>" ++
    "<pre><code>" ++ String.intercalate "\n" (rows.map showRow) ++ "</code></pre>"

def processTabs (src : String) (checkOnly pretty : Bool) : Except String String := do
  if checkOnly then
    let (_,ds,t) ← checkSource src
    Purity.check ds t
    return "OK"
  let v ← evalTabs src
  return render v (pretty && pureJSON v)

#print axioms evalTabs_sound
end Native.Layout

def report (src : String) (checkOnly pretty tabs toNFJ html : Bool)
    (toLayout : Bool := false)
    (pasteCol : Option (Bool × Nat) := none)
    (fmtOnly : Bool := false) : IO UInt32 := do
  if fmtOnly then
    match Native.Format.formatNfj src with
    | .ok out => IO.print out; return 0
    | .error msg => IO.eprintln ("NewfoundJSON: " ++ msg); return 1
  if let some (reindentOnly, col) := pasteCol then
    let res := if reindentOnly then Native.Layout.reindentTabs col src
      else Native.Layout.pasteTabs col src
    match res with
    | .ok out => IO.print out; return 0
    | .error msg => IO.eprintln ("NewfoundJSON: " ++ msg); return 1
  if toLayout then
    match Native.Layout.toTabs src true with
    | .ok out => IO.print out; return 0
    | .error msg => IO.eprintln ("NewfoundJSON: " ++ msg); return 1
  let result := if html then .ok (Native.Layout.preview src)
    else if toNFJ then Native.Layout.translate src
    else if tabs then Native.Layout.processTabs src checkOnly pretty
    else Native.process src checkOnly pretty
  match result with
  | .ok s => IO.println s; return 0
  | .error msg => IO.eprintln ("NewfoundJSON: " ++ msg); return 1

def usage := "NewfoundJSON (native)\nnfj [--tabs] [--pretty | --check-only | --fmt | --to-nfj | --to-tabs | --tabs-html | --paste-tabs COL | --reindent-tabs COL] [file | -e expression | --batch]\nWithout a file, reads stdin. Batch reads one ordinary program per line.\n--fmt formats braced .nfj source with four spaces per positive depth.\n--tabs or a .nfjt file selects tab layout. --to-nfj translates layout without evaluation.\n--to-tabs converts a stratified ordinary program to tab layout.\n--paste-tabs COL converts or shifts a .nfj/.nfjt snippet to tab column COL.\n--reindent-tabs COL shifts leading tabs of a .nfjt snippet so its base column is COL.\n--tabs-html prints an HTML preview with highlighted tabs."

def main (args : List String) : IO UInt32 := do
  try
    let mut flags := args
    let mut pretty := false
    let mut checkOnly := false
    let mut fmtOnly := false
    let mut tabs := false
    let mut toNFJ := false
    let mut html := false
    let mut toLayout := false
    let mut pasteCol : Option (Bool × Nat) := none
    repeat
      match flags with
      | "--pretty"::xs => pretty := true; flags := xs
      | "--check-only"::xs => checkOnly := true; flags := xs
      | "--fmt"::xs => fmtOnly := true; flags := xs
      | "--tabs"::xs => tabs := true; flags := xs
      | "--to-nfj"::xs => toNFJ := true; tabs := true; flags := xs
      | "--to-tabs"::xs => toLayout := true; flags := xs
      | "--tabs-html"::xs => html := true; tabs := true; flags := xs
      | "--paste-tabs"::colStr::xs =>
        let some col := colStr.toNat? | do IO.eprintln usage; return 2
        if pasteCol.isSome then IO.eprintln usage; return 2
        pasteCol := some (false, col); flags := xs
      | "--reindent-tabs"::colStr::xs =>
        let some col := colStr.toNat? | do IO.eprintln usage; return 2
        if pasteCol.isSome then IO.eprintln usage; return 2
        pasteCol := some (true, col); flags := xs
      | _ => break
    if (toNFJ && html) || ((toNFJ || html) && (checkOnly || pretty)) then
      IO.eprintln usage; return 2
    if toLayout && (tabs || checkOnly || pretty) then IO.eprintln usage; return 2
    if pasteCol.isSome && (tabs || checkOnly || pretty || toLayout || toNFJ || html) then
      IO.eprintln usage; return 2
    if fmtOnly && (tabs || checkOnly || pretty || toLayout || toNFJ || html || pasteCol.isSome) then
      IO.eprintln usage; return 2
    match flags with
    | ["--help"] | ["-h"] => IO.println usage; return 0
    | ["--batch"] =>
      if tabs || toLayout || pasteCol.isSome || fmtOnly then
        IO.eprintln "tab layout or --fmt requires a complete program"; return 2
      let stream ← IO.getStdin
      repeat
        let line ← stream.getLine
        if line.isEmpty then break
        let status ← report line checkOnly pretty false false false
        (← IO.getStdout).flush
        if status != 0 then return status
      return 0
    | ["-e",src] | ["--expr",src] => report src checkOnly pretty tabs toNFJ html toLayout pasteCol fmtOnly
    | [] | ["-"] =>
      let stream ← IO.getStdin
      let mut input := ""
      repeat
        let line ← stream.getLine
        if line.isEmpty then break
        input := input ++ line
      report input checkOnly pretty tabs toNFJ html toLayout pasteCol fmtOnly
    | [path] =>
      if path.startsWith "-" then IO.eprintln usage; return 2
      if fmtOnly && path.endsWith ".nfjt" then IO.eprintln usage; return 2
      report (← IO.FS.readFile path) checkOnly pretty (tabs || path.endsWith ".nfjt") toNFJ html toLayout pasteCol fmtOnly
    | _ => IO.eprintln usage; return 2
  catch err =>
    IO.eprintln (toString err)
    return 1
