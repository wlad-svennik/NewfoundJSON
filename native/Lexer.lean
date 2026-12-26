import Engine

namespace Native.Text
def localStart (c : Char) := c.isLower || c == '_'

/-- One step per input character. A decoded string keeps the opening
    quote as its token tag. The closing quote is discarded. -/
inductive Mode where
  | idle | skip | comment | ident | zero | whole | dot | fraction
  | exp | sign | exponent | quoted | escape | lowSlash (a : Nat) | lowU (a : Nat)
  | hex (remaining value : Nat) (high : Option Nat)

inductive Edit where
  | keep (m : Mode)
  | push (m : Mode) (c : Char)
  | start (m : Mode) (first : Option Char)
  | punct (c : Char) (double : Bool)
  | bad (msg : String)

def initial (c next : Char) (offset : Nat) : Edit :=
  if c == '\n' || c == '\r' then .punct '\n' false
  else if c.isWhitespace then .start .idle none
  else if c == '-' && next == '-' then .start .comment none
  else if c == '"' then .start .quoted (some c)
  else if c.isDigit then .start (if c == '0' then .zero else .whole) (some c)
  else if c == '$' && !localStart next then .bad "invalid high variable"
  else if c.isAlpha || c == '_' || c == '$' then .start .ident (some c)
  else if (c == '=' || c == '!') && next == '=' then .punct c true
  else if "{}()<>[]:,;=+-*/.".contains c then .punct c false
  else .bad s!"unexpected character '{c}' at byte {offset}"

def expOrEnd (c next : Char) (pos : Nat) :=
  if c == 'e' || c == 'E' then Edit.push .exp c else initial c next pos
def fracOrEnd (c next : Char) (pos : Nat) :=
  if c == '.' then Edit.push .dot c else expOrEnd c next pos

def hexStep (r v : Nat) (a : Option Nat) (c : Char) : Edit :=
  let z := c.toLower
  if !(z.isDigit || ('a' ≤ z && z ≤ 'f')) then .bad "expected four hexadecimal digits after \\u"
  else
    let b := v*16 + (z.toNat - (if z.isDigit then 48 else 87))
    if r > 1 then .keep (.hex (r-1) b a)
    else match a with
      | some hi =>
        if b < 0xdc00 || b > 0xdfff then .bad "bad surrogate pair"
        else .push .quoted (Char.ofNat (0x10000+(hi-0xd800)*1024+(b-0xdc00)))
      | none =>
        if 0xd800 ≤ b && b ≤ 0xdbff then .keep (.lowSlash b)
        else if 0xdc00 ≤ b && b ≤ 0xdfff then .bad "unpaired low surrogate"
        else .push .quoted (Char.ofNat b)

def tick (c next : Char) (pos : Nat) : Mode → Edit
  | .idle => initial c next pos
  | .skip => .keep .idle
  | .comment => if c == '\n' || c == '\r' then .punct '\n' false else .keep .comment
  | .ident => if c.isAlphanum || c == '_' then .push .ident c else initial c next pos
  | .zero => fracOrEnd c next pos
  | .whole => if c.isDigit then .push .whole c else fracOrEnd c next pos
  | .dot => if c.isDigit then .push .fraction c else .bad "missing fractional part"
  | .fraction => if c.isDigit then .push .fraction c else expOrEnd c next pos
  | .exp =>
    if c == '-' || c == '+' then .push .sign c
    else if c.isDigit then .push .exponent c else .bad "missing exponent"
  | .sign => if c.isDigit then .push .exponent c else .bad "missing exponent"
  | .exponent => if c.isDigit then .push .exponent c else initial c next pos
  | .quoted =>
    if c == '"' then .start .idle none
    else if c.toNat < 32 then .bad "unescaped control character"
    else if c == '\\' then .keep .escape else .push .quoted c
  | .escape => match c with
    | '"' | '\\' | '/' => .push .quoted c
    | 'n' => .push .quoted '\n'
    | 'r' => .push .quoted '\r'
    | 't' => .push .quoted '\t'
    | 'b' => .push .quoted '\x08'
    | 'f' => .push .quoted '\x0c'
    | 'u' => .keep (.hex 4 0 none)
    | _ => .bad "invalid JSON escape"
  | .hex r v a => hexStep r v a c
  | .lowSlash a => if c == '\\' then .keep (.lowU a) else .bad "missing low surrogate"
  | .lowU a => if c == 'u' then .keep (.hex 4 0 (some a)) else .bad "missing low surrogate"

structure Scan where
  mode : Mode := .idle
  word : List Char := []
  prior : List String := []
  pos : Nat := 0

def flush (s : Scan) := if s.word.isEmpty then s.prior else String.mk s.word.reverse::s.prior

def edit (s : Scan) (pos : Nat) : Edit → Except String Scan
  | .keep m => .ok {s with mode := m, pos}
  | .push m c => .ok ⟨m,c::s.word,s.prior,pos⟩
  | .start m c => .ok ⟨m,c.toList,flush s,pos⟩
  | .punct c dbl =>
    let t := if dbl then String.mk [c,'='] else String.mk [c]
    .ok ⟨if dbl then .skip else .idle,[],t::flush s,pos⟩
  | .bad msg => .error msg

def finish (s : Scan) : Except String (List String) :=
  match s.mode with
  | .dot => .error "missing fractional part"
  | .exp | .sign => .error "missing exponent"
  | .quoted => .error "unterminated string"
  | .escape => .error "missing escape"
  | .hex .. => .error "incomplete Unicode escape"
  | .lowSlash _ | .lowU _ => .error "missing low surrogate"
  | _ => .ok (flush s).reverse

def scan : List Char → Scan → Except String (List String)
  | [],s => finish s
  | c::cs,s =>
    match edit s (s.pos+c.utf8Size) (tick c (cs.headD '\x00') s.pos s.mode) with
    | .error msg => .error msg
    | .ok s' => scan cs s'

def lex (src : String) := scan src.toList {}
end Native.Text
