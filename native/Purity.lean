/- Static check for finitary arguments in the prototype. Inference caches
   a summary for each global and visits both sides of every expression.
   The evaluator also checks that each low variable receives a finitary value. -/
import Engine
namespace Native.Purity
open Bridge

inductive Info where
  | simple (clean : Bool)
  | str (s : String)
  | prim (op : String)
  | lam (p : P) (body : Bool)
  | mapped (f : Info)
  | folded (f : Info)
  | obj (fields : Info) (fallback : Option (P × Bool))
  | nil
  | cell (clean : Bool) (k : Option String) (head tail : Info)
  | alias (value : Info)

def clean : Info → Bool
  | .simple b | .cell b .. => b
  | .nil | .str _ => true
  | .obj fs none => clean fs
  | .alias t => clean t
  | _ => false

def resolve : Info → Info
  | .alias t => t
  | t => t

def low : P → Bool
  | .lo _ => true
  | .cons p q => low p || low q
  | _ => false

def arity : P → Nat
  | .cons _ q => 1 + arity q
  | _ => 0

def length : Info → Nat
  | .cell _ none _ xs => 1 + length xs
  | _ => 0

def checkArg (p : P) (a : Info) : Bool :=
  match p,a with
  | .cons x xs, .cell _ none y ys =>
    if arity xs == length ys then checkArg x y && checkArg xs ys
    else !(low x || low xs) || clean a
  | _,_ => !low p || clean a

def allArgs (p : P) : Info → Bool
  | .nil => true
  | .cell _ none x xs => checkArg p x && allArgs p xs
  | t => checkArg p t

def fieldInfo (k : String) : Info → Option Bool
  | .cell _ (some key) x xs =>
    (fieldInfo k xs).or (if k == key then some (clean x) else none)
  | _ => none

def call (f a : Info) (mapped : Bool) : Except String Bool := do
  let pat := match f with
    | .lam p _ | .obj _ (some (p,_)) => some p
    | _ => none
  if let some p := pat then
    let ok := if mapped then allArgs p a else checkArg p a
    if !ok then throw "low binder requires statically pure JSON"
  match f with
  | .lam _ b => return b
  | .obj fs fb =>
    let fallback := (fb.map Prod.snd).getD true
    if !mapped then
      if let .str k := a then return (fieldInfo k fs).getD fallback
    return clean fs && fallback
  | _ => return clean f

def applyInfo (f a : Info) : Except String Info := do
  match resolve f with
  | .prim "Fold" => return .folded (resolve a)
  | .prim "Map" => return .mapped (resolve a)
  | .prim "If" =>
    if let .cell _ none _ (.cell _ none x (.cell _ none y .nil)) := a then
      return .simple (clean x && clean y)
    return .simple (clean a)
  | .prim "Merge" => return .simple (clean a)
  | .prim _ => return .simple true
  | .folded g =>
    -- Empty input returns the seed. Every nonempty prefix must also be data.
    let ok := (← call g a false)
    return .simple (clean a && ok)
  | .mapped g => return .simple (← call g a true)
  | g => return .simple (← call g a false)

abbrev Context := String → Info
abbrev Pending := List (Option String × Info)

def finish (xs : Pending) (y : Info) : Except String Info :=
  .ok (xs.foldl (fun rest (k,x) =>
    match k,x,rest with
    | none, .obj fs none, .lam p body => .obj fs (some (p,body))
    | _,_,_ => .cell (clean x && clean rest) k x rest) y)

def inferInfo (env : Context) (t : E) (acc : Pending := []) : Except String Info :=
  match t with
  | .v name => finish acc (.simple (!name.startsWith "$"))
  | .g name => finish acc (.alias (resolve (env name)))
  | .ref .. => .error "internal reference in source"
  | .lit "str" s => finish acc (.str s)
  | .lit .. => finish acc (.simple true)
  | .fn op => finish acc (.prim op)
  | .lam p b => do finish acc (.lam p (clean (← inferInfo env b [])))
  | .nil => finish acc .nil
  | .obj fs => do finish acc (.obj (← inferInfo env fs []) none)
  | .cell k a b => do
    let x ← inferInfo env a []
    inferInfo env b ((k,x)::acc)
  | .ap f a => do
    let r ← applyInfo (← inferInfo env f []) (← inferInfo env a [])
    finish acc r

def check (ds : Bindings) (t : E) : Except String Unit := do
  let mut env : Context := fun _ => .simple false
  for (name,rhs) in ds do
    let summary ← inferInfo env rhs
    let old := env
    env := fun x => if x == name then summary else old x
  discard <| inferInfo env t
end Native.Purity
