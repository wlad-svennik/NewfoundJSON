/- Executable specification of scalar primitives. Integers stay exact.
   Finite floats use an integer ratio rounded to 53 binary digits with
   a minimum quantum of 2^-1074. No C library decimal conversion. -/
import Objects
namespace Bridge

deriving instance BEq for P
deriving instance BEq for E
abbrev Scalar := String × String
def scalarBool (b : Bool) : Scalar := ("bool", toString b)

namespace Num
structure Q where
  n : Int
  d : Nat := 1
  negZero : Bool := false
  deriving Inhabited

def negative (x : Q) := x.n < 0 || (x.n == 0 && x.negZero)

def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d * 2
  if r > d || (r == d && q % 2 == 1) then q+1 else q

def binary (x : Q) : Except String Q := do
  let a := x.n.natAbs
  if a == 0 then return {n := 0, negZero := negative x}
  let k := (a.log2 : Int) - x.d.log2
  if k > 1024 then throw "number out of range"
  let k := if (a <<< (-k).toNat) < (x.d <<< k.toNat) then k-1 else k
  let e := max (-1074) (k-52)
  let m := roundEven (a <<< (-e).toNat) (x.d <<< e.toNat)
  if e > 971 || (e == 971 && m >= 2^53) then throw "number out of range"
  let v : Int := m <<< e.toNat
  return ⟨if x.n < 0 then -v else v, 1 <<< (-e).toNat, m == 0 && x.n < 0⟩

def scale10 (a : Nat) (k : Int) : Q :=
  ⟨a * 10^k.toNat, 10^(-k).toNat, false⟩

def parse (s : String) : Except String Q := do
  let mut minus := false
  let mut a := 0
  let mut frac : Nat := 0
  let mut dot := false
  let mut inExp := false
  let mut expNeg := false
  let mut exp : Nat := 0
  for c in s.toList do
    if c.isDigit then
      let d := c.toNat - 48
      if inExp then exp := exp*10 + d
      else
        a := a*10 + d
        if dot then frac := frac+1
    else if c == '.' then dot := true
    else if c == 'e' || c == 'E' then inExp := true
    else if c == '-' then
      if inExp then expNeg := true else minus := true
    else if c != '+' then throw "bad decimal"
  let k : Int := (if expNeg then -(exp : Int) else exp) - frac
  if a == 0 || k < -(s.length : Int) - 325 then return ⟨0,1,minus⟩
  if k > 309 then throw "number out of range"
  let q := scale10 a k
  binary {q with n := if minus then -q.n else q.n}

def zeros (n : Nat) := String.mk (List.replicate n '0')

def format (m : Nat) (k : Int) : String :=
  let raw := toString m
  let digits := raw.dropRightWhile (· == '0')
  let pos := (raw.length : Int) + k
  if pos > 16 || pos <= -4 then
    let e := pos - 1
    let tail := if digits.length > 1 then "." ++ digits.drop 1 else ""
    digits.take 1 ++ tail ++ (if e < 0 then "e-" else "e+") ++
      (if e.natAbs < 10 then "0" else "") ++ toString e.natAbs
  else if pos <= 0 then "0." ++ zeros (-pos).toNat ++ digits
  else if pos.toNat >= digits.length then digits ++ zeros (pos.toNat - digits.length) ++ ".0"
  else digits.take pos.toNat ++ "." ++ digits.drop pos.toNat

/-- Compute the decimal interval which rounds to the given binary64
    value. Work in quarter-ulps to include the smaller lower gap at
    powers of two. Remove as many decimal places as this interval permits. -/
def render (x : Q) : String := Id.run do
  let sign := if negative x then "-" else ""
  if x.n == 0 then return sign ++ "0.0"
  let a := x.n.natAbs
  let k := (a.log2 : Int) - x.d.log2
  let e := max (-1074) (k-52)
  let m := (a <<< (-e).toNat) / (x.d <<< e.toNat)
  -- 30103/100000 approximates log10(2) on the finite exponent range.
  let guess := k * 30103 / 100000
  let p := if a * 10^(-guess).toNat < x.d * 10^guess.toNat then guess-1
           else if a * 10^(-(guess+1)).toNat >= x.d * 10^(guess+1).toNat then guess+1
           else guess
  let q := p-16
  let unit := (10^(-q).toNat : Nat) <<< e.toNat
  let den := (4*10^q.toNat : Nat) <<< (-e).toNat
  let num := 4*m*unit
  let left := if m == 2^52 && e > -1074 then unit else 2*unit
  let odd := m%2
  let mut lo := (num-left+odd+den-1)/den
  let mut hi := (num+2*unit-odd)/den
  let mut shift : Nat := 0
  for _ in [:16] do
    let l := (lo+9)/10
    let h := hi/10
    if h < l then break
    lo := l
    hi := h
    shift := shift+1
  let best := if lo == hi then lo else min hi (max lo (roundEven num (den * 10^shift)))
  return sign ++ format best (q+shift)

def number : E → Except String Q
  | .lit "float" s => parse s
  | .lit "int" s => do
    let some n := s.toInt? | throw "bad integer"
    return {n}
  | _ => .error "expected a number"

def isInt : E → Bool
  | .lit "int" _ => true
  | _ => false

def result (int : Bool) (x : Q) : Except String Scalar := do
  if int then return ("int",toString x.n)
  return ("float",render (← binary x))

def cmp (op : String) (o : Ordering) : Except String Scalar :=
  match op with
  | "LT" => .ok (scalarBool (o == .lt))
  | "GT" => .ok (scalarBool (o == .gt))
  | "LE" => .ok (scalarBool (o != .gt))
  | "GE" => .ok (scalarBool (o != .lt))
  | _ => .error ("bad operands for " ++ op)

def calculate (op : String) (a b : E) : Except String Scalar := do
  if let (.lit "str" x,.lit "str" y) := (a,b) then return ← cmp op (compare x y)
  let x ← number a
  let y ← number b
  let integers := isInt a && isInt b
  if !["+", "-", "*", "/"].contains op then
    return ← cmp op (compare (x.n * y.d) (y.n * x.d))
  let x ← if !integers && isInt a then binary x else pure x
  let y ← if !integers && isInt b then binary y else pure y
  let neg := negative x != negative y
  match op with
  | "+" => result integers ⟨x.n*y.d+y.n*x.d, x.d*y.d, negative x && negative y⟩
  | "-" => result integers ⟨x.n*y.d-y.n*x.d, x.d*y.d, negative x && !negative y⟩
  | "*" => result integers ⟨x.n*y.n, x.d*y.d, neg⟩
  | _ =>
    if y.n == 0 then throw "division by zero"
    result false ⟨(if y.n < 0 then -x.n else x.n)*y.d,x.d*y.n.natAbs,neg⟩
end Num

/-- Equality ignores object key order and shadowed entries in data.
    Lambda bodies are compared as syntax. -/
def canon : E → E
  | .obj xs =>
    let ps := (plainDict (unpack (canon xs))).mergeSort (fun a b => a.1 <= b.1)
    .obj (fields ps)
  | .cell k x y => .cell k (canon x) (canon y)
  | .lit "float" "-0.0" => .lit "float" "0.0"
  | t => t

def scalarEval (op : String) (a : E) : Except String Scalar := do
  match op,a with
  | "Not", .lit "bool" s => return scalarBool (s == "false")
  | "neg", t =>
    let x ← Num.number t
    Num.result (Num.isInt t) ⟨-x.n,x.d,!Num.negative x⟩
  | "==", .cell none x (.cell none y .nil) => return scalarBool (canon x == canon y)
  | "!=", .cell none x (.cell none y .nil) => return scalarBool (canon x != canon y)
  | name, .cell none x (.cell none y .nil) => Num.calculate name x y
  | _,_ => throw ("invalid argument to " ++ op)
end Bridge
