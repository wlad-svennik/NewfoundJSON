import Parser
import Purity
import FlattenRun
namespace Native
open Bridge NewfoundJSON.Language

def evalText (src : String) : Except String E :=
  match Text.parse src with
  | .error msg => .error msg
  | .ok (ds,t) =>
    match Purity.check ds t with
    | .error msg => .error msg
    | .ok () => Flatten.run ds t

/-- The parser and the static check for finitary arguments need no correctness hypotheses
    for the executable soundness result at the syntax-tree boundary. -/
theorem evalText_sound {src v} (h : evalText src = .ok v) :
    ∃ ds t, Text.parse src = .ok (ds,t) ∧ Purity.check ds t = .ok () ∧
      accepts noNames ds t = true ∧ Flatten.placed ds t = true ∧
      Flatten.Semantics ds t v ∧
      Terminates (erase nilEnv v) := by
  unfold evalText at h
  split at h
  · contradiction
  · rename_i ds t hp
    split at h
    · contradiction
    · rename_i hc
      exact ⟨ds,t,hp,hc,Flatten.run_sound h⟩

#print axioms evalText_sound

def hex (s : String) (n : Nat) : String :=
  [4096,256,16,1].foldl (fun acc k => acc.push (Nat.digitChar (n / k % 16))) (s ++ "\\u")

def quote (s : String) : String :=
  (s.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | '\x08' => acc ++ "\\b"
    | '\x0c' => acc ++ "\\f"
    | _ =>
      let n := c.toNat
      if n >= 65536 then hex (hex acc (0xd800 + (n-65536)/1024)) (0xdc00 + n%1024)
      else if n < 32 || n >= 127 then hex acc n
      else acc.push c) "\"").push '"'

def fmtPattern (p : P) (inside : Bool := false) : String :=
  match p with
  | .hi x | .lo x => x
  | .nil => if inside then "" else "[]"
  | .cons x xs =>
    let s := fmtPattern x false ++ (match xs with
      | .nil => ""
      | _ => ", " ++ fmtPattern xs true)
    if inside then s else "[" ++ s ++ "]"

def pad (d : Nat) := "\n" ++ String.mk (List.replicate (2*d) ' ')

def render (e : E) (pretty : Bool := false) (d : Nat := 0) (tail : Bool := false)
    (buf : String := "") (closeArray : Bool := false) : String :=
  match e with
  | .v x | .g x | .fn x | .ref x _ => buf ++ x
  | .lit "str" v => buf ++ quote v
  | .lit _ v => buf ++ v
  | .nil => if tail then buf else buf ++ "[]"
  | .lam p b => (render b false 0 false (buf ++ "{" ++ fmtPattern p ++ ": ")) ++ "}"
  | .obj .nil => buf ++ "{}"
  | .obj fs =>
    let s := render fs pretty (d+1) true (buf ++ "{")
    s ++ (if pretty then pad d else "") ++ "}"
  | .cell none (.obj fs) (.lam p b) =>
    let s := render fs false 0 true (buf ++ "{")
    (render b false 0 false (s ++ ", " ++ fmtPattern p ++ ": ")) ++ "}"
  | .cell k x xs =>
    let level := if tail then d else d+1
    let s := if tail then buf else buf ++ "["
    let s := if pretty then s ++ pad level else s
    let s := match k with | none => s | some key => s ++ quote key ++ ": "
    let s := render x pretty level false s
    match xs with
    | .nil =>
      if tail && !closeArray then s
      else s ++ (if pretty then pad (level-1) else "") ++ "]"
    | _ => render xs pretty level true (s ++ if pretty then "," else ", ") (!tail || closeArray)
  | .ap (.fn "neg") a =>
    let v := render a false 0 false ""
    if v.startsWith "-" || (match a with | .ap .. => true | _ => false)
    then buf ++ "-(" ++ v ++ ")" else buf ++ "-" ++ v
  | .ap (.fn op) (.cell none x (.cell none y .nil)) =>
    if ["+","-","*","/","==","!="].contains op then
      let l := render x false 0 false (buf ++ "(")
      (render y false 0 false (l ++ " " ++ op ++ " ")) ++ ")"
    else
      let l := render x false 0 false (buf ++ "<" ++ op ++ "> [")
      (render y false 0 false (l ++ ", ")) ++ "]"
  | .ap (.lam (.lo "") _) (.obj (.cell (some "") x .nil)) =>
    (render x false 0 false (buf ++ "{")) ++ "}"
  | .ap f a =>
    let s := render f false 0 false (buf ++ "<")
    render a false 0 false (s ++ "> ")

def process (src : String) (checkOnly pretty : Bool) : Except String String := do
  if checkOnly then
    let (ds,t) ← Text.parse src
    if !accepts noNames ds t then throw "level clash, duplicate name or undefined variable"
    Purity.check ds t
    return "OK"
  let v ← evalText src
  return render v (pretty && pureJSON v)
end Native
