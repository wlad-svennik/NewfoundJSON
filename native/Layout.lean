import Parser
import TabGrammar
import TabRows

/-!
Layout mode for NewfoundJSON. The lexer, punctuation and the ordinary
precedence parser are deterministic. The only implicit boundaries are those
of juxtaposition and lambda bodies. At *every* such site, even in a nested
object, the grammar requests a tree whose printing is the given column
stream. A successful derivation never assumes that the stack parser ran.
-/
namespace Native.Layout
open Bridge

inductive Grammar (α : Type) where
  | done (x : α)
  | error (msg : String)
  | read (atLine : Nat) (ls : List Line) (resume : Int → Term → Grammar α)

def Grammar.bind (g : Grammar α) (f : α → Grammar β) : Grammar β :=
  match g with
  | .done a => f a
  | .error e => .error e
  | .read l ls k => .read l ls fun i t => (k i t).bind f

instance : Monad Grammar where
  pure := .done
  bind := Grammar.bind

/-- Independent of parse: use any tree that generates precisely this stream. -/
inductive Derives : Grammar α → α → Prop where
  | done : Derives (.done x) x
  | read {k : Int → Term → Grammar α} :
      ls = emit n t → Derives (k n t) x → Derives (.read line ls k) x

def solve : Grammar α → Except String α
  | .done x => .ok x
  | .error e => .error e
  | .read l ls k =>
    match parse ls with
    | some (n,t) => solve (k n t)
    | none => .error s!"line {l}: incomplete lambda or inconsistent tab levels in application"

theorem solve_iff {g : Grammar α} {x : α} :
    solve g = .ok x ↔ Derives g x := by
  constructor
  · induction g with
    | done a => intro h; cases h; exact .done
    | error _ => intro h; cases h
    | read l ls k ih =>
      simp only [solve]
      split
      · rename_i n t hp
        exact fun h => .read (parse_iff.mp hp) (ih n t h)
      · intro h; contradiction
  · intro h
    induction h with
    | done => rfl
    | read h _ ih => rw [solve, h, parse_emit]; exact ih

theorem derivation_unique {g : Grammar α} {x y : α}
    (a : Derives g x) (b : Derives g y) : x = y := by
  induction a with
  | done => cases b; rfl
  | read h _ ih =>
    cases b with
    | read e sub =>
      obtain ⟨rfl,rfl⟩ := unambiguous (h.symm.trans e)
      exact ih sub

def liftResult : Except String α → Grammar α
  | .ok a => .done a
  | .error e => .error e

abbrev Tokens := List String

/-- Insert grouping around arguments so a whole arithmetic leaf is passed.
    Use the same pattern and punctuation grammar as the ordinary reader. -/
def Term.lower : Term → Tokens → Tokens
  | .var ts, tail => ts ++ tail
  | .lam pat b, tail => "{" :: (pat ++ ":" :: b.lower ("}" :: tail))
  | .app f a, tail => "<" :: f.lower (">" :: "(" :: a.lower (")" :: tail))

structure Part where
  line : Nat
  last : Nat
  col : Int
  ts : Tokens
  deriving Inhabited

def Part.head (p : Part) := p.ts.headD ""

/-- Encode (namespace, spelling) injectively with legal NewfoundJSON names.
    The prefix is applied to *every* high name, including names that already
    look qualified. Each closed global can be shifted independently. -/
def qualify (col : Int) (s : String) :=
  if s.startsWith "$" then
    (if col < 0 then "$m" else "$t") ++ toString col.natAbs ++ "_" ++ s.drop 1
  else s

/-- Reuse the ordinary lexer modes. A lambda in a string or comment is
    ordinary text. A tab cannot hide among spaces or between tokens. -/
def scanLine : List Char → Text.Scan → Except String Tokens
  | [], s => Text.finish s
  | c::cs, s => do
    let next := cs.headD '\x00'
    let action := match s.mode with
      | .quoted | .comment => Text.tick c next s.pos s.mode
      | _ =>
        if c == 'λ' then
          match Text.tick ' ' next s.pos s.mode with
          | .start .idle none => Text.Edit.punct 'λ' false
          | other => other
        else if c == '\t' then .bad "tabs must precede all spaces and code"
        else Text.tick c next s.pos s.mode
    let s' ← Text.edit s (s.pos + c.utf8Size) action
    scanLine cs s'

def lines (src : String) : Except String (List Part) := do
  let mut out := []
  let mut line := 0
  for row in ((src.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n" do
    line := line + 1
    let raw := row.toList
    let tabs := (raw.takeWhile (· == '\t')).length
    let rest := raw.drop tabs
    if rest.all Char.isWhitespace then continue
    let ts ← (scanLine rest {}).mapError (fun msg => s!"line {line}: {msg}")
    for t in ts do
      out := (⟨line,line,tabs,[t]⟩ : Part) :: out
  return out.reverse

def problem (line : Nat) (msg : String) : Grammar α :=
  .error s!"line {line}: {msg}"

def operator (s : String) : Bool :=
  ["+","-","*","/","==","!=","<"].contains s

/-- Maximal inline operator expressions stay together. Adjacent operands
    at the same indentation (e.g. PROXY THEN) are separate heads. -/
def collect : List Part → List Line → Nat → Bool → Grammar (List Line)
  | [], acc, _, _ => return acc.reverse
  | p::ps, acc, last, op => do
    if p.head == "λ" then
      let b::rest := ps | problem p.line "missing parameter after λ"
      if b.line != p.line || !(b.head == "[" || Text.binderToken b.head) then
        problem p.line "expected a name or tuple on the λ line"
      else
        collect rest (.lam p.col b.ts :: acc) 0 false
    else
      let isOp := operator p.head
      if let .var d ts :: more := acc then
        if (p.line == last && (op || isOp)) ||
            (p.col == d && (op || Text.continuesRhs p.head)) then
          return ← collect ps (.var d (ts ++ p.ts) :: more) p.last isOp
      collect ps (.var p.col p.ts :: acc) p.last isOp

def expression (ps : List Part) (expected : Option Int) : Grammar Tokens := do
  let some first := ps.head? | return []
  let ls ← collect ps [] 0 false
  let (n,t) ← Grammar.read first.line ls (fun i t => .done (i,t))
  if let some d := expected then
    if d != n then
      return ← problem first.line s!"expression at tab level {n}, expected {d}"
  return t.lower []

private def ifSegment : Nat → Part → List Part → Option Int → Grammar Tokens
  | 0, kw, _, _ => problem kw.line "nested else-if limit"
  | fuel + 1, kw, more, d => do
    if d.any (· != kw.col) then
      return ← problem kw.line "if and its branches must stay at the enclosing tab level"
    let before := more.takeWhile (fun p => p.head != "else")
    let after := more.drop before.length
    let body :: condRev := before.reverse | problem kw.line "missing if body"
    if body.head != "(" || condRev.isEmpty then
      return ← problem kw.line "expected condition and (...) after if"
    if body.col != kw.col then
      return ← problem kw.line "if and its branches must stay at the enclosing tab level"
    let cond ← expression condRev.reverse (some kw.col)
    match after with
    | [] => return ["if"] ++ cond ++ body.ts
    | [el, elseBody] =>
      if elseBody.head != "(" then
        return ← problem el.line "expected (...) after else"
      if el.col != kw.col || elseBody.col != kw.col then
        return ← problem el.line "if and its branches must stay at the enclosing tab level"
      return ["if"] ++ cond ++ body.ts ++ ["else"] ++ elseBody.ts
    | el :: nextKw :: nextMore =>
      if nextKw.head == "if" then
        if el.col != kw.col || nextKw.col != kw.col then
          return ← problem el.line "if and its branches must stay at the enclosing tab level"
        let tail ← ifSegment fuel nextKw nextMore (some kw.col)
        return ["if"] ++ cond ++ body.ts ++ ["else"] ++ tail
      else
        problem el.line "expected (...) or if after else"
    | el :: _ => problem el.line "missing else body"

/-- Punctuation delimits expression slots. A key labels its value, so its
    own column is irrelevant. Local binders, in contrast, occupy the same
    column as their initialisers. -/
def segment (rev : List Part) (d : Option Int) (sep : String) : Grammar Tokens := do
  let ps := rev.reverse
  match ps with
  | [] => return []
  | [k] =>
    if sep == ":" && k.head.startsWith "\"" then return k.ts
    expression ps d
  | kw::pat::rest =>
    if kw.head == "for" then
      if let word::more := rest then
        if word.head == "in" then
          let body::back := more.reverse | problem kw.line "missing loop body"
          if body.head != "(" then return ← problem kw.line "expected (...) after loop source"
          if [kw,pat,word,body].any (fun x => x.col != kw.col) || d.any (· != kw.col) then
            return ← problem kw.line "for and its body must stay at the enclosing tab level"
          let xs ← expression back.reverse (some kw.col)
          return ["for"] ++ pat.ts ++ ["in"] ++ xs ++ body.ts
    if kw.head == "if" && (pat :: rest).any (fun p => p.head == "(") then
      return ← ifSegment ((pat :: rest).length + 1) kw (pat :: rest) d
    expression ps d

private def isStepHead : List Part → Bool
  | kw :: pat :: _ =>
    if kw.head == "for" then pat.head == "[" || Text.binderToken pat.head
    else if pat.head == "=" then kw.head == "[" || Text.binderToken kw.head
    else false
  | _ => false

private def isColonEqStepHead : List Part → Bool
  | pat :: colon :: eq :: _ =>
    (pat.head == "[" || Text.binderToken pat.head) && colon.head == ":" && eq.head == "="
  | _ => false

/-- Process a sequence between matching delimiters, or one top-level
    expression. Leave punctuation in place for Text.program. -/
def slots (ps : List Part) (d : Option Int) : Grammar Tokens := do
  -- With no column changes or λ there cannot be implicit application.
  -- Keep the line breaks so the ordinary parser decides whether an if/else
  -- updates a local, returns a value, or continues a larger expression.
  if let first :: _ := ps then
    if !d.any (· != first.col) && ps.all (fun p => p.col == first.col && p.head != "λ") then
      let mut prior := first.line
      let mut acc : Tokens := []
      for p in ps do
        if p.line > prior then acc := "\n" :: acc
        acc := p.ts.reverse ++ acc
        prior := p.last
      return acc.reverse
  let mut rev : List Part := []
  let mut out : Tokens := []
  let mut inStep := false
  let mut lastLine := 0
  let mut rem := ps
  while !rem.isEmpty do
    let p :: tail := rem | break
    rem := tail
    let t := p.head
    let atBlockCol := match d with | some c => p.col == c | none => p.col == 0
    let prev := (rev.headD default).head
    let implicitBreak :=
      !rev.isEmpty && inStep && p.line > lastLine && atBlockCol &&
      !["else",";",",",":","="].contains t && !Text.continuesRhs t &&
      !operator prev && prev != "else"
    if implicitBreak then
      let xs ← segment rev d ";"
      out := ";" :: (xs.reverse ++ out)
      rev := []
      inStep := false
    if [",",":",";","="].contains t then
      let xs ← segment rev d t
      out := t :: (xs.reverse ++ out)
      rev := []
      if t == ";" || t == "," then inStep := false
      else if t == "=" then inStep := true
    else
      if rev.isEmpty && (isStepHead (p :: tail) || isColonEqStepHead (p :: tail) ||
          (t == "if" && tail.any (fun q => q.head == "("))) then
        inStep := true
      rev := p :: rev
    lastLine := p.last
  let xs ← segment rev d ""
  return out.reverse ++ xs

def closing : String → Option String
  | "(" => some ")"
  | "[" => some "]"
  | "{" => some "}"
  | "<" => some ">"
  | _ => none

structure Frame where
  start : Part
  close : String
  inside : Int
  prior : List Part

/-- Inline contents inherit the usual bracket shift. A fresh line supplies
    its own column; an expression slot must still finish at the required
    depth. Closing punctuation on its own line aligns with the opener. -/
def groups (ps : List Part) : Grammar (List Part) := do
  let mut stack : List Frame := []
  let mut rev : List Part := []
  let mut last := 0
  for token in ps do
    let t := token.head
    let col := match stack with
      | f::_ => if token.line == f.start.line then f.inside else token.col
      | [] => token.col
    if let some stop := closing t then
      let inside := if t == "{" then col+1 else if t == "<" then col-1 else col
      stack := ⟨{token with col}, stop, inside, rev⟩ :: stack
      rev := []
    else if [")","]","}",">"].contains t then
      let f::rest := stack | return ← problem token.line s!"unexpected '{t}'"
      if t != f.close then return ← problem token.line s!"expected '{f.close}'"
      if last != token.line && col != f.start.col then
        return ← problem token.line s!"align '{t}' with its opener at tab level {f.start.col}"
      let inner ← slots rev.reverse (some f.inside)
      let block := {f.start with last := token.line, ts := f.start.head :: (inner ++ [t])}
      rev := block :: f.prior
      stack := rest
    else
      rev := {token with col, ts := [qualify col t]} :: rev
    last := token.line
  if let f::_ := stack then return ← problem f.start.line s!"missing '{f.close}'"
  return rev.reverse

def isDefinition : List Part → Bool
  | x::colon::eq::_ => x.head.front.isUpper && colon.head == ":" && eq.head == "="
  | _ => false

def declaration (rev : List Part) : Grammar Tokens := do
  let ps := rev.reverse
  let x::_::_::rhs := ps | problem (ps.headD default).line "expected NAME := expression"
  if !isDefinition ps || rhs.isEmpty then
    return ← problem x.line "expected NAME := expression"
  let ts ← slots rhs none
  if !(Text.program ts).1.isOk then
    return ← problem x.line "expected a complete definition body"
  return x.head :: ":" :: "=" :: (ts ++ [";"])

/-- A flush-left head can still belong to a pending lambda body. Terminate
    at the first flush-left boundary where the RHS layout is complete. -/
def complete (rev : List Part) : Bool :=
  match solve (declaration rev) with
  | .ok _ => true
  | .error _ => false

theorem complete_iff (rev : List Part) :
    complete rev = true ↔ ∃ ts, Derives (declaration rev) ts := by
  simp only [complete, ← solve_iff]
  cases solve (declaration rev) <;> simp

/-- A top-level semicolon is optional. Each global infers its own root. -/
def top (ps : List Part) : Grammar Tokens := do
  let mut rev : List Part := []
  let mut out := []
  let mut last := 0
  let mut lhs := false
  let mut rhs := false
  for p in ps do
    let stop := lhs && p.head == ";"
    if stop || (rhs && p.col == 0 && p.line > last && !Text.continuesRhs p.head && complete rev) then
      let ds ← declaration rev
      out := ds.reverse ++ out
      rev := []
      lhs := false
      rhs := false
    if !stop then
      if lhs then rhs := true
      if let [colon, x] := rev then
        if x.head.front.isUpper && colon.head == ":" && p.head == "=" then lhs := true
      rev := p :: rev
    last := p.last
  if lhs then return ← problem last "missing final expression after definition"
  let result ← slots rev.reverse none
  return out.reverse ++ result

def freeLayout (src : String) : Grammar Tokens := do
  let ps ← liftResult (lines src)
  let pieces ← groups ps
  top pieces

/-- A vertical parenthesised head can also be infix. In the fully aligned
    spelling, keep original names when ordinary lexical binding is already
    valid. Programs relying on distinct same-spelled names across columns
    continue through the general namespace resolver. -/
def aligned (src : String) : Option Tokens := do
  let ts ← TabRows.tokens src
  let .ok (ds,t) := (Text.program ts).1 | none
  guard (accepts noNames ds t)
  return ts

def tokens (src : String) : Grammar Tokens :=
  match aligned src with
  | some ts => .done ts
  | none => freeLayout src

/-- A single authoritative token expansion for execution and export. -/
def syntaxOf (src : String) : Grammar (Tokens × Bindings × E) := do
  let ts ← tokens src
  let ast ← liftResult (Text.program ts).1
  return (ts,ast)

def readProgram (src : String) := solve (syntaxOf src)

def Parses (src : String) (ts : Tokens) (ds : Bindings) (e : E) :=
  Derives (syntaxOf src) (ts,ds,e)

theorem read_iff {src ts ds e} :
    readProgram src = .ok (ts,ds,e) ↔ Parses src ts ds e := solve_iff

/-- Every choice of implicit boundaries in the entire source, including
    those inside delimited groups, gives the very same expansion and AST. -/
theorem source_unambiguous {src ts us ds es e f}
    (a : Parses src ts ds e) (b : Parses src us es f) :
    ts = us ∧ ds = es ∧ e = f := by
  exact Prod.mk.inj (derivation_unique a b) |>.imp_right Prod.mk.inj

#print axioms read_iff
#print axioms source_unambiguous

end Native.Layout
