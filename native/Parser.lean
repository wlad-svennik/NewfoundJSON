import Lexer
namespace Native.Text
open Bridge
def builtins := ["Map","Fold","Filter","Merge","If","And","Or","Not","LT","GT","LE","GE"]
def isVar (s : String) := localStart s.front && !["true","false","null"].contains s

def dropNl : List String → List String
  | "\n"::ts => dropNl ts
  | ts => ts

def peekNonNl : Nat → List String → List String
  | 0, _ => []
  | _, [] => []
  | k, "\n"::ts => peekNonNl k ts
  | k+1, t::ts => t :: peekNonNl k ts

def hasNonNl (ts : List String) : Bool :=
  !(dropNl ts).isEmpty

def precedence : List String → Nat
  | "<"::"Or"::">"::_ => 1
  | "<"::"And"::">"::_ => 2
  | "<"::name::">"::_ => if ["LE","LT","GE","GT"].contains name then 3 else 6
  | "=="::_ | "!="::_ => 3
  | "+"::_ | "-"::_ => 4
  | "*"::_ | "/"::_ => 5
  | "<"::_ => 6
  | _ => 0

def literal (t : String) : Except String E := do
  if t == "true" || t == "false" then return .lit "bool" t
  if t == "null" then return .lit "null" t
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

/- A block is a list of ordinary local bindings, stored in reverse order.
   Writes escaping a loop body are its loop-carried state. Nested expression
   blocks close independently, so no closure ever captures a mutable cell. -/
structure Block where
  locals : List String := []
  writes : List String := []
  steps : List (P × E) := []

def restore : List (P × E) → E → E
  | [], result => result
  | (p,rhs)::more, result => restore more (.ap (.lam p result) rhs)

def note (locals : List String) : List String → List String → List String
  | [], ws => ws
  | x::xs, ws =>
    if locals.contains x || ws.contains x then note locals xs ws
    else note locals xs (ws ++ [x])

def Block.add (b : Block) (p : P) (rhs : E) (update : Bool) : Block :=
  if update then { b with writes := note b.locals (names p) b.writes, steps := (p,rhs)::b.steps }
  else { b with locals := names p ++ b.locals, steps := (p,rhs)::b.steps }

def stateVar (s : String) := if s.startsWith "$" then P.hi s else P.lo s
def statePat : List String → P
  | [x] => stateVar x
  | xs => xs.foldr (fun x p => .cons (stateVar x) p) .nil
def stateExpr : List String → E
  | [x] => .v x
  | xs => xs.foldr (fun x a => .cell none (.v x) a) .nil

def loopTerm (item : P) (items : E) (b : Block) : E :=
  let state := stateExpr b.writes
  let step := E.lam (.cons (statePat b.writes) (.cons item .nil)) (restore b.steps state)
  .ap (.ap (.fn "Fold") step) (arr [state,items])

def closeLoop (outer : Block) (item : P) (items : E) (b : Block) : Block :=
  { outer with
    writes := note outer.locals b.writes outer.writes
    steps := (statePat b.writes,loopTerm item items b)::outer.steps }

def branchTerm (cond : E) (b1 b2 : Block) (ws : List String) : E :=
  let state := stateExpr ws
  .ap (.fn "If") (arr [cond, restore b1.steps state, restore b2.steps state])

def closeBranch (outer : Block) (cond : E) (b1 b2 : Block) : Block :=
  let ws := note [] b2.writes b1.writes
  { outer with
    writes := note outer.locals ws outer.writes
    steps := (statePat ws, branchTerm cond b1 b2 ws)::outer.steps }

def Block.used (b : Block) (x : String) := b.locals.contains x || b.writes.contains x

-- Restrict lookahead to possible pattern tokens. Parenthesised arrays
-- and named variables called "for" or "if" remain ordinary expressions.
def binderToken (s : String) := isVar s || s.startsWith "$"
def loopStart (ts : List String) : Bool :=
  match peekNonNl 2 ts with
  | "for"::x::_ => x == "[" || binderToken x
  | _ => false

def isFieldIdent (s : String) : Bool :=
  s.front.isAlpha || s.front == '_'

def exprStart (t : String) : Bool :=
  ["(","[","{","<","-","true","false","null"].contains t ||
  t.startsWith "\"" || t.front.isDigit || t.front.isUpper ||
  isVar t || t.startsWith "$"

def assignment : List String → Bool
  | "="::_ => true
  | ":"::"="::_ => true
  | _ => false

def colonStart : List String → Bool
  | ":"::"="::_ => false
  | ":"::_ => true
  | _ => false

def afterTuple (after : List String → Bool) : List String → Nat → Bool
  | [], _ => false
  | "\n"::ts, n => afterTuple after ts n
  | "["::ts, n => afterTuple after ts (n+1)
  | "]"::ts, 0 => after (peekNonNl 2 ts)
  | "]"::ts, n+1 => afterTuple after ts n
  | x::ts, n => (x == "," || binderToken x) && afterTuple after ts n

def patFollowedBy (after : List String → Bool) (ts : List String) : Bool :=
  match dropNl ts with
  | "["::more => afterTuple after more 0
  | x::more => binderToken x && after (peekNonNl 2 more)
  | _ => false

def bindingStart (ts : List String) : Bool :=
  patFollowedBy assignment ts

def lambdaStart (ts : List String) : Bool :=
  patFollowedBy colonStart ts

def skipBalanced : List String → List String → Option (List String)
  | [], _ => none
  | t::ts, [] =>
    if t == "(" then skipBalanced ts [")"] else none
  | t::ts, c::stk =>
    let stk? :=
      if t == "(" then some (")"::c::stk)
      else if t == "[" then some ("]"::c::stk)
      else if t == "{" then some ("}"::c::stk)
      else if t == "<" then some (">"::c::stk)
      else if [")","]","}",">"].contains t then
        if t == c then some stk else none
      else some (c::stk)
    match stk? with
    | none => none
    | some [] => some ts
    | some stk' => skipBalanced ts stk'

def takeBalancedInner : List String → List String → List String → Option (List String × List String)
  | [], _, _ => none
  | t::ts, [], _ =>
    if t == "(" then takeBalancedInner ts [")"] [] else none
  | t::ts, c::stk, acc =>
    let stk? :=
      if t == "(" then some (")"::c::stk)
      else if t == "[" then some ("]"::c::stk)
      else if t == "{" then some ("}"::c::stk)
      else if t == "<" then some (">"::c::stk)
      else if [")","]","}",">"].contains t then
        if t == c then some stk else none
      else some (c::stk)
    match stk? with
    | none => none
    | some [] => some (acc.reverse, ts)
    | some stk' => takeBalancedInner ts stk' (t::acc)

mutual
def scanCondFuel : Nat → List String → List String → Bool → Bool → Option (List String × List String)
  | 0, _, _, _, _ => none
  | fuel+1, ts, stk, prevEnded, afterDot =>
    match dropNl ts with
    | [] => none
    | t::rest =>
      match stk with
      | c::more =>
        if t == "(" then scanCondFuel fuel rest (")"::c::more) false false
        else if t == "[" then scanCondFuel fuel rest ("]"::c::more) false false
        else if t == "{" then scanCondFuel fuel rest ("}"::c::more) false false
        else if t == "<" then scanCondFuel fuel rest (">"::c::more) false false
        else if [")","]","}",">"].contains t then
          if t != c then none
          else
            let ended := more.isEmpty && t != ">"
            scanCondFuel fuel rest more ended false
        else
          scanCondFuel fuel rest (c::more) false false
      | [] =>
        if afterDot then
          if isFieldIdent t then scanCondFuel fuel rest [] true false
          else none
        else if prevEnded && t == "(" then
          takeBalancedInner (t::rest) [] []
        else if [";",",",":","=",")","]","}",">","else"].contains t then
          none
        else if !prevEnded && t == "if" then
          match scanIfFuel fuel (t::rest) with
          | some (true, _, afterInner) => scanCondFuel fuel afterInner [] true false
          | _ => none
        else if t == "(" then
          scanCondFuel fuel rest [")"] false false
        else if t == "[" then
          scanCondFuel fuel rest ["]"] false false
        else if t == "{" then
          scanCondFuel fuel rest ["}"] false false
        else if t == "<" then
          scanCondFuel fuel rest [">"] false false
        else if t == "." then
          if prevEnded then scanCondFuel fuel rest [] false true else none
        else if ["+","-","*","/","==","!="].contains t then
          scanCondFuel fuel rest [] false false
        else
          scanCondFuel fuel rest [] true false

def scanIfFuel : Nat → List String → Option (Bool × List String × List String)
  | 0, _ => none
  | fuel+1, ts =>
    match dropNl ts with
    | "if"::more =>
      let cmore := dropNl more
      match cmore with
      | [] => none
      | x::_ =>
        if !exprStart x then none
        else
          match scanCondFuel fuel cmore [] false false with
          | none => none
          | some (thenInner, afterThen) =>
            match dropNl afterThen with
            | "else"::afterElseKw =>
              match dropNl afterElseKw with
              | "if"::tail =>
                match scanIfFuel fuel ("if"::tail) with
                | some (hasE, _, fin) => some (hasE, thenInner, fin)
                | none => some (false, thenInner, afterThen)
              | "("::tail =>
                match skipBalanced ("("::tail) [] with
                | some afterElse => some (true, thenInner, afterElse)
                | none => some (false, thenInner, afterThen)
              | _ => some (false, thenInner, afterThen)
            | _ => some (false, thenInner, afterThen)
    | _ => none
end

def scanIfChain (ts : List String) : Option (Bool × List String × List String) :=
  scanIfFuel (2 * ts.length + 2) ts

def ifExprStart (ts : List String) : Bool :=
  (scanIfChain ts).isSome

def isBuiltinInfix : List String → Bool
  | "<"::op::">"::_ => ["Or","And","Merge","LT","GT","LE","GE"].contains op
  | _ => false

def lastTopSegment (ts : List String) : List String :=
  let rec go (rem : List String) (stk : List String) (curRev : List String) : List String :=
    match rem with
    | [] => curRev.reverse
    | t::rest =>
      match stk with
      | c::more =>
        let stk' :=
          if t == "(" then ")"::c::more
          else if t == "[" then "]"::c::more
          else if t == "{" then "}"::c::more
          else if t == "<" then ">"::c::more
          else if t == c then more
          else c::more
        go rest stk' (t::curRev)
      | [] =>
        if t == "(" then go rest [")"] (t::curRev)
        else if t == "[" then go rest ["]"] (t::curRev)
        else if t == "{" then go rest ["}"] (t::curRev)
        else if t == "<" then go rest [">"] (t::curRev)
        else if t == ";" || t == "\n" then
          if !hasNonNl rest then curRev.reverse
          else go rest [] []
        else go rest [] (t::curRev)
  go ts [] []

def isStepSegment : Nat → List String → Bool
  | 0, _ => false
  | fuel+1, seg =>
    if loopStart seg || bindingStart seg then true
    else if (dropNl seg).headD "" != "if" then false
    else match scanIfChain seg with
      | none => false
      | some (false, _, _) => true
      | some (true, inner, _) => isStepSegment fuel (lastTopSegment inner)

def ifStepStart (ts : List String) : Bool :=
  if (dropNl ts).headD "" != "if" then false
  else match scanIfChain ts with
  | none => false
  | some (hasElse, thenInner, afterChain) =>
    if !hasElse then true
    else
      let hasNl := afterChain.headD "" == "\n"
      let rem := peekNonNl 3 afterChain
      let h := rem.headD ""
      if h == ";" then true
      else if !hasNl then false
      else if ["",")","}",",","]"].contains h then false
      else if ["+","*","/","==","!=","."].contains h || isBuiltinInfix rem then false
      else if h == "-" || h == "<" then
        let seg := lastTopSegment thenInner
        isStepSegment (seg.length + 1) seg
      else true

def ifStart (ts : List String) : Bool :=
  if (dropNl ts).headD "" != "if" then false else ifExprStart ts

def lineEndsWithSemi : List String → List String → Bool
  | [], _ => false
  | t::rest, c::more =>
    if t == "(" then lineEndsWithSemi rest (")"::c::more)
    else if t == "[" then lineEndsWithSemi rest ("]"::c::more)
    else if t == "{" then lineEndsWithSemi rest ("}"::c::more)
    else if t == "<" then lineEndsWithSemi rest (">"::c::more)
    else if [")","]","}",">"].contains t then
      if t == c then lineEndsWithSemi rest more else false
    else lineEndsWithSemi rest (c::more)
  | t::rest, [] =>
    if t == "\n" then false
    else if t == ";" then true
    else if [")","]","}",","].contains t then false
    else if t == "(" then lineEndsWithSemi rest [")"]
    else if t == "[" then lineEndsWithSemi rest ["]"]
    else if t == "{" then lineEndsWithSemi rest ["}"]
    else if t == "<" then lineEndsWithSemi rest [">"]
    else lineEndsWithSemi rest []

inductive NlMode where
  | free | stmt

def continuesAfterNl (mode : NlMode) (rest : List String) : Bool :=
  let rem := peekNonNl 3 rest
  let h := rem.headD ""
  if h == "" then false
  else match mode with
    | .free => true
    | .stmt =>
      if ["+","*","/","==","!=","."].contains h || isBuiltinInfix rem then true
      else if h == "-" || h == "<" then lineEndsWithSemi (dropNl rest) []
      else false

/-- {e} introduces an object field one level down and projects it
    through an ordinary low binder. No token can name the empty local.
    Only the argument of this generated binder defers its purity check. -/
def promote (e : E) : E :=
  .ap (.lam (.lo "") (.ap (.v "") (.lit "str" "")))
      (.obj (.cell (some "") e .nil))

inductive Val where
  | block (b : Block)
  | tm (x : E)
  | pat (p : P)
  | name (x : String)
abbrev Stack := List Val × Bindings

inductive Op where
  | beginBlock | endBlock | store (update : Bool) | loop | branch | branchNoElse
  | nop | name | key | value | binder | builtin | neg | app | infixOp | lam | defn
  | promote | empty | emptyObj | firstField | field | last | cons | pLast | pCons
  | dotAccess | ifExpr

def reduce (t : String) (op : Op) (s : Stack) : Except String Stack :=
  let bad := Except.error "invalid syntax stack"
  match op with
  | .beginBlock => .ok (.block {}::s.1,s.2)
  | .endBlock => match s.1 with
    | .tm x::.block b::vs =>
      if b.writes.isEmpty then .ok (.tm (restore b.steps x)::vs,s.2)
      else .error s!"'{b.writes.headD ""}' needs a local ':=' before '='"
    | _ => bad
  | .store update => match s.1 with
    | .tm rhs::.pat p::.block b::vs =>
      if !update && (names p).any b.used then .error "already bound or updated, use '=' to update"
      else .ok (.block (b.add p rhs update)::vs,s.2)
    | _ => bad
  | .loop => match s.1 with
    | .block b::.tm items::.pat p::.block outer::vs =>
      if (names p).any b.used then .error "loop item is read-only"
      else if b.writes.isEmpty then .error "a for body must update an enclosing local"
      else .ok (.block (closeLoop outer p items b)::vs,s.2)
    | _ => bad
  | .branch => match s.1 with
    | .block b2::.block b1::.tm cond::.block outer::vs =>
      if b1.writes.any b2.locals.contains || b2.writes.any b1.locals.contains then
        .error "branch local shadows an updated outer local"
      else if b1.writes.isEmpty && b2.writes.isEmpty then
        .error "an if step must update an enclosing local"
      else .ok (.block (closeBranch outer cond b1 b2)::vs,s.2)
    | _ => bad
  | .branchNoElse => match s.1 with
    | .block b1::.tm cond::.block outer::vs =>
      if b1.writes.isEmpty then .error "an if step must update an enclosing local"
      else .ok (.block (closeBranch outer cond b1 {})::vs,s.2)
    | _ => bad
  | .nop => .ok s
  | .name => .ok (.name t::s.1,s.2)
  | .key => .ok (.name (t.drop 1)::s.1,s.2)
  | .builtin => .ok (.tm (.fn t)::s.1,s.2)
  | .value =>
    -- Honour earlier definitions of formerly available global names.
    if (t == "Fold" || t == "Filter") && s.2.any (fun d => d.1 == t) then .ok (.tm (.g t)::s.1,s.2)
    else (literal t).map (fun x => (.tm x::s.1,s.2))
  | .binder =>
    if isVar t then .ok (.pat (.lo t)::s.1,s.2)
    else if t.startsWith "$" then .ok (.pat (.hi t)::s.1,s.2)
    else .error s!"expected binder, found '{t}'"
  | .promote => match s.1 with | .tm x::vs => .ok (.tm (promote x)::vs,s.2) | _ => bad
  | .neg => match s.1 with | .tm x::vs => .ok (.tm (.ap (.fn "neg") x)::vs,s.2) | _ => bad
  | .app => match s.1 with | .tm x::.tm f::vs => .ok (.tm (.ap f x)::vs,s.2) | _ => bad
  | .infixOp => match s.1 with
    | .tm y::.tm f::.tm x::vs => .ok (.tm (.ap f (.cell none x (.cell none y .nil)))::vs,s.2)
    | _ => bad
  | .lam => match s.1 with | .tm x::.pat p::vs => .ok (.tm (.lam p x)::vs,s.2) | _ => bad
  | .defn => match s.1 with | .tm x::.name k::vs => .ok (vs,(k,x)::s.2) | _ => bad
  | .empty => .ok (.tm .nil::s.1,s.2)
  | .emptyObj => .ok (.tm (.obj .nil)::s.1,s.2)
  | .last => match s.1 with | .tm x::vs => .ok (.tm (.cell none x .nil)::vs,s.2) | _ => bad
  | .cons => match s.1 with | .tm xs::.tm x::vs => .ok (.tm (.cell none x xs)::vs,s.2) | _ => bad
  | .pLast => match s.1 with | .pat x::vs => .ok (.pat (.cons x .nil)::vs,s.2) | _ => bad
  | .pCons => match s.1 with | .pat xs::.pat x::vs => .ok (.pat (.cons x xs)::vs,s.2) | _ => bad
  | .firstField => match s.1 with
    | .tm x::.name k::vs => .ok (.tm (.obj (.cell (some k) x .nil))::vs,s.2)
    | _ => bad
  | .field => match s.1 with
    | .tm (.obj fs)::.tm x::.name k::vs => .ok (.tm (.obj (.cell (some k) x fs))::vs,s.2)
    | .tm (.lam p b)::.tm x::.name k::vs =>
      .ok (.tm (.cell none (.obj (.cell (some k) x .nil)) (.lam p b))::vs,s.2)
    | .tm (.cell none (.obj fs) fb)::.tm x::.name k::vs =>
      .ok (.tm (.cell none (.obj (.cell (some k) x fs)) fb)::vs,s.2)
    | _ => bad
  | .dotAccess => match s.1 with
    | .tm x::vs => .ok (.tm (.ap x (.lit "str" t))::vs,s.2)
    | _ => bad
  | .ifExpr => match s.1 with
    | .tm e2::.tm e1::.tm c::vs =>
      .ok (.tm (.ap (.fn "If") (.cell none c (.cell none e1 (.cell none e2 .nil))))::vs,s.2)
    | _ => bad

inductive BlockMode where
  | paren | body | brace | topLevel
  deriving BEq

inductive Task where
  | sequence (bm : BlockMode) | assign (bm : BlockMode) | afterStep (bm : BlockMode)
  | enterBody | enterBraceBlock | optElse | closeBlock (bm : BlockMode)
  | top | endDef | expr (mode : NlMode) (minPrec : Nat) | atom (mode : NlMode)
  | more (mode : NlMode) (minPrec : Nat) (compared : Bool)
  | eat (token : String) | act (op : Op)
  | pat | pTail
  | array | aTail | object (first : Bool) | oTail
  | dotTail | dotField | enterExprParen | reqElse | ifChain

def rank : Task → Nat
  | .top | .array => 6
  | .sequence _ => 5
  | .expr _ _ => 3
  | .object _ => 9
  | _ => 1
def weight : List Task → Nat
  | [] => 0
  | k::ks => rank k + weight ks

/-- A shift consumes a token and can expose only bounded work. An
    expansion consumes no input and strictly decreases pending work. -/
inductive Move (task : Task) where
  | shift (op : Op) (todo : List Task) (bound : weight todo ≤ 24)
  | expand (op : Op) (todo : List Task) (smaller : weight todo < rank task)
  | fail (msg : String)

def isGlobalAssign : List String → Bool
  | ":"::"="::_ => true
  | "="::_ => true
  | _ => false

def plan (ts : List String) (task : Task) : Move task :=
  let t := ts.headD ""
  let rest := ts.tail
  match task with
  | .top =>
    if t == "\n" then .shift .nop [.top] (by decide)
    else
      let crest := peekNonNl 2 rest
      if t.front.isUpper && isGlobalAssign crest then
        if builtins.contains t && t != "Fold" && t != "Filter" then .fail s!"invalid definition '{t}'"
        else if crest.headD "" == "=" then .fail s!"expected ':=' after '{t}'"
        else .shift .name [.eat ":", .eat "=", .expr .stmt 1, .endDef, .act .defn, .top] (by decide)
      else .expand .beginBlock [.sequence .topLevel] (by decide)
  | .endDef =>
    if t == ";" then .shift .nop [] (by decide)
    else if t == "\n" then
      if (dropNl rest).headD "" == ";" then .shift .nop [.endDef] (by decide)
      else .shift .nop [] (by decide)
    else .fail s!"expected ';' or newline, found '{t}'"
  | .expr mode k => .expand .nop [.atom mode,.more mode k false] (by simp [weight,rank])
  | .atom mode =>
    if t == "\n" then .shift .nop [.atom mode] (by simp [weight,rank])
    else if t == "if" && ifExprStart ts then
      .shift .nop [.expr .free 1,.enterExprParen,.reqElse,.act .ifExpr,.dotTail] (by simp [weight,rank])
    else match t with
      | "<" => .shift .nop [.expr .free 1,.eat ">",.atom mode,.act .app] (by simp [weight,rank])
      | "-" => .shift .nop [.atom mode,.act .neg] (by simp [weight,rank])
      | "(" => .shift .beginBlock [.sequence .paren,.dotTail] (by decide)
      | "[" => .shift .nop [.array,.dotTail] (by decide)
      | "{" => .shift .nop [.object true,.dotTail] (by decide)
      | _ => .shift .value [.dotTail] (by decide)
  | .sequence bm =>
    if t == "\n" then .shift .nop [.sequence bm] (by simp [weight,rank])
    else if t == "for" && loopStart ts then
      .shift .nop [.pat,.eat "in",.expr .free 1,.enterBody,.act .loop,.afterStep bm] (by simp [weight,rank])
    else if t == "if" && (if bm == .body then ifExprStart ts else ifStepStart ts) then
      .shift .nop [.expr .free 1,.enterBody,.optElse,.afterStep bm] (by simp [weight,rank])
    else if (t == "[" || binderToken t) && bindingStart ts then .expand .nop [.pat,.assign bm] (by simp [weight,rank])
    else if bm == .body then
      if t == ")" then .shift .nop [] (by decide)
      else .fail "expected local binding or update in block body"
    else .expand .nop [.expr .free 1,.closeBlock bm] (by simp [weight,rank])
  | .assign bm =>
    if t == "\n" then .shift .nop [.assign bm] (by simp [weight,rank])
    else if t == ":" then
      .shift .nop [.eat "=",.expr .stmt 1,.act (.store false),.afterStep bm] (by simp [weight,rank])
    else if t == "=" then
      .shift .nop [.expr .stmt 1,.act (.store true),.afterStep bm] (by simp [weight,rank])
    else .fail "expected ':=' or '='"
  | .afterStep bm =>
    if t == ";" then .shift .nop [.sequence bm] (by simp [weight,rank])
    else if bm == .body && t == ")" then .shift .nop [] (by decide)
    else if t == "\n" then
      let h := (dropNl rest).headD ""
      if h == ";" || (bm == .body && h == ")") then .shift .nop [.afterStep bm] (by simp [weight,rank])
      else .shift .nop [.sequence bm] (by simp [weight,rank])
    else .fail "expected ';' or newline between steps"
  | .enterBody =>
    if t == "\n" then .shift .nop [.enterBody] (by decide)
    else if t == "(" then .shift .beginBlock [.sequence .body] (by decide)
    else .fail "expected '(' before block body"
  | .enterBraceBlock =>
    if t == "\n" then .shift .nop [.enterBraceBlock] (by decide)
    else if t == ":" then .shift .beginBlock [.sequence .brace] (by decide)
    else .fail s!"expected ':', found '{t}'"
  | .optElse =>
    if t == "\n" then
      if (dropNl rest).headD "" == "else" then .shift .nop [.optElse] (by decide)
      else .expand .branchNoElse [] (by simp [weight,rank])
    else if t == "else" then
      if (dropNl rest).headD "" == "if" && ifExprStart rest then
        .shift .beginBlock [.eat "if",.expr .free 1,.enterBody,.optElse,.act .branch] (by simp [weight,rank])
      else
        .shift .nop [.enterBody,.act .branch] (by simp [weight,rank])
    else .expand .branchNoElse [] (by simp [weight,rank])
  | .closeBlock bm =>
    if t == "\n" then .shift .nop [.closeBlock bm] (by simp [weight,rank])
    else match bm with
      | .paren | .body =>
        if t == ")" then .shift .endBlock [] (by decide)
        else .fail "expected ')'"
      | .brace =>
        if t == "}" then .shift .endBlock [] (by decide)
        else .fail "expected '}'"
      | .topLevel => .expand .endBlock [] (by simp [weight,rank])
  | .more mode k seen =>
    if t == "\n" then
      if continuesAfterNl mode rest then .shift .nop [.more mode k seen] (by simp [weight,rank])
      else .expand .nop [] (by simp [weight,rank])
    else
      let p := precedence (peekNonNl 3 ts)
      if p < k then .expand .nop [] (by simp [weight,rank])
      else if p == 3 && seen then .fail "parenthesize chained comparisons"
      else
        let ops := [Task.expr mode (p+1), .act .infixOp, .more mode k (seen || p == 3)]
        if t == "<" then .shift .nop (.expr .free 1::.eat ">"::ops) (by simp [ops,weight,rank])
        else .shift .builtin ops (by simp [ops,weight,rank])
  | .eat expected =>
    if t == "\n" && expected != "\n" then .shift .nop [.eat expected] (by simp [weight,rank])
    else if t == expected then .shift .nop [] (by decide)
    else .fail s!"expected '{expected}', found '{t}'"
  | .act op => .expand op [] (by simp [weight,rank])
  | .pat =>
    if t == "\n" then .shift .nop [.pat] (by decide)
    else if t == "[" then .shift .nop [.pat,.pTail] (by decide)
    else .shift .binder [] (by decide)
  | .pTail =>
    if t == "\n" then .shift .nop [.pTail] (by decide)
    else if t == "," then .shift .nop [.pat,.pTail,.act .pCons] (by decide)
    else if t == "]" then .shift .pLast [] (by decide)
    else .fail s!"expected ']', found '{t}'"
  | .array =>
    if t == "\n" then .shift .nop [.array] (by decide)
    else if t == "]" then .shift .empty [] (by decide)
    else .expand .nop [.expr .free 1,.aTail] (by decide)
  | .aTail =>
    if t == "\n" then .shift .nop [.aTail] (by decide)
    else if t == "," then .shift .nop [.expr .free 1,.aTail,.act .cons] (by decide)
    else if t == "]" then .shift .last [] (by decide)
    else .fail s!"expected ']', found '{t}'"
  | .object first =>
    if t == "\n" then .shift .nop [.object first] (by simp [weight,rank])
    else
      if first && t == "}" then .shift .emptyObj [] (by decide)
      else if first && !colonStart (peekNonNl 2 rest) && !lambdaStart ts then
        .expand .beginBlock [.sequence .brace,.act .promote] (by simp [rank,weight])
      else if t.startsWith "\"" then .shift .key [.eat ":",.expr .free 1,.oTail] (by decide)
      else .expand .nop [.pat,.enterBraceBlock,.act .lam] (by simp [rank,weight])
  | .oTail =>
    if t == "\n" then .shift .nop [.oTail] (by decide)
    else if t == "," then .shift .nop [.object false,.act .field] (by decide)
    else if t == "}" then .shift .firstField [] (by decide)
    else .fail s!"expected '}', found '{t}'"
  | .dotTail =>
    if t == "\n" then
      if (dropNl rest).headD "" == "." then .shift .nop [.dotTail] (by decide)
      else .expand .nop [] (by simp [weight,rank])
    else if t == "." then .shift .nop [.dotField,.dotTail] (by decide)
    else .expand .nop [] (by simp [weight,rank])
  | .dotField =>
    if t == "\n" then .shift .nop [.dotField] (by decide)
    else if isFieldIdent t then .shift .dotAccess [] (by decide)
    else .fail s!"expected field name after '.', found '{t}'"
  | .enterExprParen =>
    if t == "\n" then .shift .nop [.enterExprParen] (by decide)
    else if t == "(" then .shift .beginBlock [.sequence .paren] (by decide)
    else .fail s!"expected '(', found '{t}'"
  | .reqElse =>
    if t == "\n" then .shift .nop [.reqElse] (by decide)
    else if t == "else" then
      if (dropNl rest).headD "" == "if" && ifExprStart rest then .shift .nop [.ifChain] (by decide)
      else .shift .nop [.enterExprParen] (by decide)
    else .fail s!"expected 'else', found '{t}'"
  | .ifChain =>
    if t == "\n" then .shift .nop [.ifChain] (by decide)
    else .shift .nop [.expr .free 1,.enterExprParen,.reqElse,.act .ifExpr] (by simp [weight,rank])

abbrev Answer := Except String (Bindings × E)
def done : List String → Stack → Answer
  | [], ([.tm x],ds) => .ok (ds.reverse,x)
  | [], _ => .error "invalid final syntax stack"
  | t::_, _ => .error s!"trailing token '{t}'"

/-- The outer Option distinguishes an exhausted budget from a syntax error. -/
def drive : Nat → List Task → List String → Stack → Option (Answer × Nat)
  | 0,_,_,_ => none
  | n+1,[],ts,s => some (done ts s,n)
  | n+1,k::ks,ts,s =>
    match plan ts k with
    | .fail msg => some (.error msg,n)
    | .expand op todo _ =>
      match reduce "" op s with
      | .error msg => some (.error msg,n)
      | .ok z => drive n (todo++ks) ts z
    | .shift op todo _ =>
      match ts with
      | [] => some (.error "unexpected end of input",n)
      | t::us =>
        match reduce t op s with
        | .error msg => some (.error msg,n)
        | .ok z => drive n (todo++ks) us z

def budget (ts : List String) := 25*ts.length+7
def program (ts : List String) : Answer × Nat :=
  let gas := budget ts
  match drive gas [.top] ts ([],[]) with
  | none => (.error "parser budget exhausted",gas)
  | some (a,b) => (a,gas-b)

def parse (src : String) : Answer := do
  let ts ← lex src
  (program ts).1

/-- Return 0-based line indices in `norm` (LF-normalized) where a newline acted
    as an implicit `;` separator for `--fmt` and `--paste-tabs` canonicalization. -/
def implicitSemiLines (norm : String) : List Nat :=
  match lex norm with
  | .error _ => []
  | .ok ts =>
    let rec walk : Nat → List Task → List String → Stack → Nat → Nat → List Nat → List Nat
      | 0, _, _, _, _, _, acc => acc.reverse
      | _, [], _, _, _, _, acc => acc.reverse
      | n+1, k::ks, rem, s, lineIdx, lastCodeLine, acc =>
        match plan rem k with
        | .fail _ => acc.reverse
        | .expand op todo _ =>
          match reduce "" op s with
          | .error _ => acc.reverse
          | .ok z => walk n (todo++ks) rem z lineIdx lastCodeLine acc
        | .shift op todo _ =>
          match rem with
          | [] => acc.reverse
          | t::us =>
            match reduce t op s with
            | .error _ => acc.reverse
            | .ok z =>
              let isImplicitSemi :=
                t == "\n" &&
                match k with
                | .endDef => todo.isEmpty
                | .afterStep _ =>
                  match todo with
                  | [.sequence _] => true
                  | _ => false
                | _ => false
              let acc' := if isImplicitSemi then lastCodeLine :: acc else acc
              let lineIdx' := if t == "\n" then lineIdx + 1 else lineIdx
              let lastCodeLine' := if t == "\n" then lastCodeLine else lineIdx
              walk n (todo++ks) us z lineIdx' lastCodeLine' acc'
    walk (budget ts) [.top] ts ([],[]) 0 0 []

end Native.Text
