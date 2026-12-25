import Lexer
namespace Native.Text
open Bridge
def builtins := ["Map","Fold","Merge","If","And","Or","Not","LT","GT","LE","GE"]
def isVar (s : String) := localStart s.front && !["true","false","null"].contains s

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

inductive Val where
  | tm (x : E)
  | pat (p : P)
  | name (x : String)
abbrev Stack := List Val × Bindings

inductive Op where
  | nop | name | key | value | binder | builtin | neg | app | infixOp | lam | letOp | defn
  | empty | emptyObj | firstField | field | last | cons | pLast | pCons

def reduce (t : String) (op : Op) (s : Stack) : Except String Stack :=
  let bad := Except.error "invalid syntax stack"
  match op,s.1 with
  | .nop,_ => .ok s
  | .name,vs => .ok (.name t::vs,s.2)
  | .key,vs => .ok (.name (t.drop 1)::vs,s.2)
  | .builtin,vs => .ok (.tm (.fn t)::vs,s.2)
  | .value,vs =>
    -- Fold was previously a legal user global. Honour an earlier binding.
    if t == "Fold" && s.2.any (fun d => d.1 == t) then .ok (.tm (.g t)::vs,s.2)
    else (literal t).map (fun x => (.tm x::vs,s.2))
  | .binder,vs =>
    if isVar t then .ok (.pat (.lo t)::vs,s.2)
    else if t.startsWith "$" then .ok (.pat (.hi t)::vs,s.2)
    else .error s!"expected binder, found '{t}'"
  | .neg,.tm x::vs => .ok (.tm (.ap (.fn "neg") x)::vs,s.2)
  | .app,.tm x::.tm f::vs => .ok (.tm (.ap f x)::vs,s.2)
  | .infixOp,.tm y::.tm f::.tm x::vs =>
    .ok (.tm (.ap f (.cell none x (.cell none y .nil)))::vs,s.2)
  | .lam,.tm x::.pat p::vs => .ok (.tm (.lam p x)::vs,s.2)
  | .letOp,.tm x::.tm rhs::.pat p::vs => .ok (.tm (.ap (.lam p x) rhs)::vs,s.2)
  | .defn,.tm x::.name k::vs => .ok (vs,(k,x)::s.2)
  | .empty,vs => .ok (.tm .nil::vs,s.2)
  | .emptyObj,vs => .ok (.tm (.obj .nil)::vs,s.2)
  | .last,.tm x::vs => .ok (.tm (.cell none x .nil)::vs,s.2)
  | .cons,.tm xs::.tm x::vs => .ok (.tm (.cell none x xs)::vs,s.2)
  | .pLast,.pat x::vs => .ok (.pat (.cons x .nil)::vs,s.2)
  | .pCons,.pat xs::.pat x::vs => .ok (.pat (.cons x xs)::vs,s.2)
  | .firstField,.tm x::.name k::vs => .ok (.tm (.obj (.cell (some k) x .nil))::vs,s.2)
  | .field,.tm (.obj fs)::.tm x::.name k::vs =>
    .ok (.tm (.obj (.cell (some k) x fs))::vs,s.2)
  | .field,.tm (.lam p b)::.tm x::.name k::vs =>
    .ok (.tm (.cell none (.obj (.cell (some k) x .nil)) (.lam p b))::vs,s.2)
  | .field,.tm (.cell none (.obj fs) fb)::.tm x::.name k::vs =>
    .ok (.tm (.cell none (.obj (.cell (some k) x fs)) fb)::vs,s.2)
  | _,_ => bad

inductive Task where
  | top | expr (minPrec : Nat) | atom | more (minPrec : Nat) (compared : Bool)
  | eat (token : String) | act (op : Op)
  | pat | pTail | binding | afterBind | array | aTail | object (first : Bool) | oTail

def rank : Task → Nat
  | .top | .array => 6
  | .expr _ => 3
  | .binding | .object _ => 9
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

def plan (ts : List String) (task : Task) : Move task :=
  let t := ts.headD ""
  let rest := ts.tail
  match task with
  | .top =>
    if rest.headD "" == "=" then
      if !t.front.isUpper || (builtins.contains t && t != "Fold") then .fail s!"invalid definition '{t}'"
      else .shift .name [.eat "=", .expr 1, .eat ";", .act .defn, .top] (by decide)
    else .expand .nop [.expr 1] (by decide)
  | .expr k => .expand .nop [.atom,.more k false] (by simp [weight,rank])
  | .atom =>
    if t == "let" && startsBinding rest then .shift .nop [.binding] (by decide)
    else match t with
      | "<" => .shift .nop [.expr 1,.eat ">",.atom,.act .app] (by decide)
      | "-" => .shift .nop [.atom,.act .neg] (by decide)
      | "(" => .shift .nop [.expr 1,.eat ")"] (by decide)
      | "[" => .shift .nop [.array] (by decide)
      | "{" => .shift .nop [.object true] (by decide)
      | _ => .shift .value [] (by decide)
  | .more k seen =>
    let p := precedence ts
    if p < k then .expand .nop [] (by simp [weight,rank])
    else if p == 3 && seen then .fail "parenthesize chained comparisons"
    else
      let ops := [Task.expr (p+1), .act .infixOp, .more k (seen || p == 3)]
      if t == "<" then .shift .nop (.expr 1::.eat ">"::ops) (by simp [ops,weight,rank])
      else .shift .builtin ops (by simp [ops,weight,rank])
  | .eat expected =>
    if t == expected then .shift .nop [] (by decide)
    else .fail s!"expected '{expected}', found '{t}'"
  | .act op => .expand op [] (by simp [weight,rank])
  | .pat =>
    if t == "[" then .shift .nop [.pat,.pTail] (by decide)
    else .shift .binder [] (by decide)
  | .pTail =>
    if t == "," then .shift .nop [.pat,.pTail,.act .pCons] (by decide)
    else if t == "]" then .shift .pLast [] (by decide)
    else .fail s!"expected ']', found '{t}'"
  | .binding => .expand .nop [.pat,.eat "=",.expr 1,.afterBind] (by decide)
  | .afterBind =>
    if t == ";" then .shift .nop [.binding,.act .letOp] (by decide)
    else if t == "in" then .shift .nop [.expr 1,.act .letOp] (by decide)
    else .fail s!"expected 'in', found '{t}'"
  | .array =>
    if t == "]" then .shift .empty [] (by decide)
    else .expand .nop [.expr 1,.aTail] (by decide)
  | .aTail =>
    if t == "," then .shift .nop [.expr 1,.aTail,.act .cons] (by decide)
    else if t == "]" then .shift .last [] (by decide)
    else .fail s!"expected ']', found '{t}'"
  | .object first =>
    if first && t == "}" then .shift .emptyObj [] (by decide)
    else if t.startsWith "\"" then .shift .key [.eat ":",.expr 1,.oTail] (by decide)
    else .expand .nop [.pat,.eat ":",.expr 1,.eat "}",.act .lam] (by simp [rank,weight])
  | .oTail =>
    if t == "," then .shift .nop [.object false,.act .field] (by decide)
    else if t == "}" then .shift .firstField [] (by decide)
    else .fail s!"expected '}', found '{t}'"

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
end Native.Text
