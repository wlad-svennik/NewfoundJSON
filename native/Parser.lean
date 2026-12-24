/- Text front end for the native CLI. Only the resulting syntax tree
   is consumed by the verified evaluator. -/
import Engine
namespace Native.Text
open Bridge

abbrev It := String.Iterator
def hex4 (it : It) : Except String (Nat × It) := do
  let mut v := 0
  let mut i := it
  for _ in [:4] do
    if !i.hasNext then throw "incomplete Unicode escape"
    let c := i.curr.toLower
    if c.isDigit then v := v*16 + (c.toNat - 48)
    else if c >= 'a' && c <= 'f' then v := v*16 + (c.toNat - 87)
    else throw "expected four hexadecimal digits after \\u"
    i := i.next
  return (v,i)

/-- A string token starts with a quote followed by the decoded content. -/
def stringToken (it : It) : Except String (String × It) := do
  let mut i := it.next
  let mut s := "\""
  while i.hasNext do
    let c := i.curr
    i := i.next
    if c == '"' then return (s,i)
    if c.toNat < 32 then throw "unescaped control character"
    if c != '\\' then
      s := s.push c
      continue
    let escape := i.curr
    if !i.hasNext then throw "missing escape"
    i := i.next
    match escape with
    | '"' | '\\' | '/' => s := s.push escape
    | 'n' => s := s.push '\n'
    | 'r' => s := s.push '\r'
    | 't' => s := s.push '\t'
    | 'b' => s := s.push '\x08'
    | 'f' => s := s.push '\x0c'
    | 'u' =>
      let (a,tail) ← hex4 i
      i := tail
      if 0xd800 <= a && a <= 0xdbff then
        if i.curr != '\\' || i.next.curr != 'u' then throw "missing low surrogate"
        let (b,tail) ← hex4 i.next.next
        if b < 0xdc00 || b > 0xdfff then throw "bad surrogate pair"
        s := s.push (Char.ofNat (0x10000 + (a - 0xd800)*1024 + (b - 0xdc00)))
        i := tail
      else if 0xdc00 <= a && a <= 0xdfff then throw "unpaired low surrogate"
      else s := s.push (Char.ofNat a)
    | _ => throw "invalid JSON escape"
  throw "unterminated string"

def numberEnd (it : It) : Except String It := do
  let mut i := it.next
  if it.curr != '0' then
    while i.hasNext && i.curr.isDigit do i := i.next
  if i.curr == '.' then
    i := i.next
    if !i.curr.isDigit then throw "missing fractional part"
    while i.hasNext && i.curr.isDigit do i := i.next
  if i.curr == 'e' || i.curr == 'E' then
    i := i.next
    if i.curr == '-' || i.curr == '+' then i := i.next
    if !i.curr.isDigit then throw "missing exponent"
    while i.hasNext && i.curr.isDigit do i := i.next
  return i

def localStart (c : Char) := c.isLower || c == '_'
def lex (src : String) : Except String (List String) := do
  let mut i := src.mkIterator
  let mut ts := []
  while i.hasNext do
    let c := i.curr
    if c.isWhitespace then
      i := i.next
      continue
    if c == '-' && i.next.curr == '-' then
      while i.hasNext && i.curr != '\n' do i := i.next
      continue
    if c == '"' then
      let (t,tail) ← stringToken i
      ts := t :: ts
      i := tail
      continue
    let start := i
    if c.isDigit then
      i ← numberEnd i
    else if c.isAlpha || c == '_' || c == '$' then
      if c == '$' && !localStart i.next.curr then throw "invalid high variable"
      i := i.next
      while i.hasNext && (i.curr.isAlphanum || i.curr == '_') do i := i.next
    else if (c == '=' || c == '!') && i.next.curr == '=' then i := i.next.next
    else if "{}()<>[]:,;=+-*/".contains c then i := i.next
    else throw s!"unexpected character '{c}' at byte {i.pos.byteIdx}"
    ts := (start.extract i) :: ts
  return ts.reverse

def builtins := ["Map","Merge","If","And","Or","Not","LT","GT","LE","GE"]
def isVar (s : String) := localStart s.front && !["true","false","null"].contains s

abbrev Parse := StateT (List String) (Except String)

def peek : Parse String := do return (← get).headD ""
def pop : Parse String := do
  let t::ts ← get | throw "unexpected end of input"
  set ts
  return t

def eat (s : String) : Parse Unit := do
  let t ← pop
  if t != s then throw s!"expected '{s}', found '{t}'"

partial def patternP : Parse P := do
  let t ← pop
  if t == "[" then
    let mut ps := [← patternP]
    while (← peek) == "," do
      eat ","
      ps := (← patternP)::ps
    eat "]"
    return ps.foldl (fun tail p => .cons p tail) .nil
  if isVar t then return .lo t
  if t.startsWith "$" then return .hi t
  throw s!"expected binder, found '{t}'"

def precedence : List String → Nat
  | "<"::"Or"::">"::_ => 1
  | "<"::"And"::">"::_ => 2
  | "<"::name::">"::_ => if ["LE","LT","GE","GT"].contains name then 3 else 6
  | "=="::_ | "!="::_ => 3
  | "+"::_ | "-"::_ => 4
  | "*"::_ | "/"::_ => 5
  | "<"::_ => 6
  | _ => 0

-- Keep "let" and "in" available as ordinary local names outside binding syntax.
def startsBinding : List String → Bool
  | "["::_ => true
  | name::"="::_ => isVar name || name.startsWith "$"
  | _ => false

mutual
partial def expr (minPrec : Nat := 1) : Parse E := do
  let mut left ← atom
  let mut compared := false
  repeat
    let p := precedence (← get)
    if p < minPrec then break
    if p == 3 && compared then throw "parenthesize chained comparisons"
    if p == 3 then compared := true
    let op ← pop
    let mut f := E.fn op
    if op == "<" then
      f ← expr 1
      eat ">"
    let right ← expr (p+1)
    left := .ap f (arr [left,right])
  return left

partial def atom : Parse E := do
  let t ← pop
  if t == "let" && startsBinding (← get) then
    -- Collect in reverse so each earlier binder encloses the later RHSs.
    let mut bindings : List (P × E) := []
    repeat
      let p ← patternP
      eat "="
      let rhs ← expr 1
      bindings := (p,rhs)::bindings
      if (← peek) != ";" then break
      eat ";"
    eat "in"
    let body ← expr 1
    return bindings.foldl (fun b (p,rhs) => .ap (.lam p b) rhs) body
  match t with
  | "<" =>
    let f ← expr 1
    eat ">"
    return .ap f (← atom)
  | "-" => return .ap (.fn "neg") (← atom)
  | "(" =>
    let e ← expr 1
    eat ")"
    return e
  | "[" =>
    let mut xs := []
    if (← peek) != "]" then
      xs := [← expr 1]
      while (← peek) == "," do
        eat ","
        xs := (← expr 1)::xs
    eat "]"
    return xs.foldl (fun tail x => .cell none x tail) .nil
  | "{" =>
    if (← peek) == "}" then
      eat "}"
      return .obj .nil
    let mut ps : Fields := []
    repeat
      if (← peek).startsWith "\"" then
        let key := (← pop).drop 1
        eat ":"
        ps := (key,← expr 1)::ps
        if (← peek) != "," then break
        eat ","
      else
        let p ← patternP
        eat ":"
        let b ← expr 1
        eat "}"
        if ps.isEmpty then return .lam p b
        return table ps.reverse (some (p,b))
    eat "}"
    return table ps.reverse none
  | "true" | "false" => return .lit "bool" t
  | "null" => return .lit "null" t
  | _ =>
    if t.startsWith "\"" then return .lit "str" (t.drop 1)
    if t.front.isDigit then
      if t.contains '.' || t.contains 'e' || t.contains 'E' then
        match Num.parse t with
        | .ok v => return .lit "float" (Num.render v)
        | .error msg => throw msg
      return .lit "int" t
    if t.front.isUpper then return if builtins.contains t then .fn t else .g t
    if isVar t || t.startsWith "$" then return .v t
    throw s!"unexpected token '{t}'"
end

def program : Parse (Bindings × E) := do
  let mut defs := []
  repeat
    let name::"="::_ ← get | break
    if !name.front.isUpper || builtins.contains name then throw s!"invalid definition '{name}'"
    eat name
    eat "="
    let rhs ← expr
    eat ";"
    defs := (name,rhs)::defs
  let t ← expr
  if !(← get).isEmpty then throw s!"trailing token '{← peek}'"
  return (defs.reverse,t)

def parse (src : String) : Except String (Bindings × E) := do
  return (← program.run (← lex src)).1
end Native.Text
