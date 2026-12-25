import PolynomialWork
namespace Carry.Work.Tests
open Bridge Carry.Bit

def checkBits : IO Unit := do
  for a in [:32] do
    for b in [:32] do
      let w := 5
      let p := times w a w b
      let q := Bit.quotient w a b
      let t := subtract w a b
      let z := round w a b
      unless p.1 == a*b && q.q == a/b && q.r == a%b && t.1 == a-b &&
             t.2.1 == decide (a < b) && z.1 == Num.roundEven a b do
        throw (IO.userError s!"bit arithmetic failed on {a} and {b}")
      let x := (a:Int)-16
      let y := (b:Int)-16
      unless (signedAdd w x y).1 == x+y && (signedMul w x y).1 == x*y do
        throw (IO.userError "signed arithmetic failed")
  for n in [0,1,9,10,100,999,12345678901234567890] do
    unless (writeNat n).1 == n.repr do throw (IO.userError "decimal output")
  for i in [:6] do
    unless (powTen 24 i).1 == 10^i do throw (IO.userError "power of ten")
  let digits := "98765"
  unless (digitsIn 20 digits digits.endPos 0 0).1 == 98765 do
    throw (IO.userError "decimal input")
  for s in ["1e99999999999999999999999","-3e-99999999999999999999","0e309","3z"] do
    let showQ := fun e => match e with
      | Except.ok q => Num.render q
      | Except.error msg => msg
    unless showQ (parseFloat s.utf8ByteSize s).1 == showQ (Num.parse s) do
      throw (IO.userError "exponent handling")
  let x : Num.Q := ⟨-31,17,false⟩
  let y : Num.Q := ⟨22,4,false⟩
  unless (products 6 x y).1 == intermediate x y do throw (IO.userError "cross products")
  for op in ["+", "-", "*", "/"] do
    let v := selectResult 6 op true x y
    let t := Bit.arithmetic Num.result op true x y
    let render := fun e => match e with
      | Except.ok ((kind, val) : Scalar) => [kind, val]
      | Except.error msg => [msg]
    unless render v == render t do throw (IO.userError "arithmetic result selection")
  unless orderNumbers 6 x y == compare (x.n*y.d) (y.n*x.d) do
    throw (IO.userError "ratio comparison")
  let .error "division by zero" := selectResult 6 "/" true x ⟨0,1,false⟩ |
    throw (IO.userError "division by zero")
  let .ok q := (Bit.binary 1120 x).1 | throw (IO.userError "rounding")
  let .ok v := Num.binary x | throw (IO.userError "original rounding")
  unless q.n == v.n && q.d == v.d && q.negZero == v.negZero do throw (IO.userError "binary mismatch")
  IO.println "Bit algorithms passed 1024 input pairs, signed and decimal tests, scalar selection, rounding and exponent guards."

def testObjects : IO Unit := do
  let a := E.lit "int" "1"
  let b := E.lit "int" "2"
  let o := fun s v => table [(s,v)] none
  let l : Fields := [("x",a),("x", o "a" a),("q",b)]
  let r : Fields := [("x",o "b" a),("x",o "a" b),("q",a)]
  let t := merged 10 l r none none
  unless t.1 == deepMerge 10 l r none none &&
      (equal t.1 (table [("q",a),("x",table [("b",a),("a",b)] none)] none)).1 do
    throw (IO.userError "nested duplicate keys")
  let x := E.lam (.hi "y") (arr [.v "x",.v "y"])
  let p := P.cons (.lo "x") (.cons (.hi "y") .nil)
  unless (beta p x (arr [b,a])).1 == some (.lam (.hi "y") (arr [b,.v "y"])) &&
    (beta p x a).1 == none do throw (IO.userError "binding or shadowing")
  let src := arr [.g "X",.g "Y",.g "X"]
  let bs := [("Y",b),("X",a)]
  unless (linkMeter bs src []).1 == link (defs bs) src do throw (IO.userError "link")
  for u in ["","abc","é","😃","ab","β","\n"] do
    for v in ["","a","é","😃","abc","β","\n"] do
      let z := lex v.data u.data
      unless orderStrings u v == compare u v && z.1 == (u == v) && (!z.2.1) == decide (u ≤ v) do throw (IO.userError "comparison")
  IO.println "Nested merges, repeated keys, equality, shadowing, failed patterns, linking and 49 string pairs passed."

#eval checkBits
#eval testObjects
end Carry.Work.Tests
