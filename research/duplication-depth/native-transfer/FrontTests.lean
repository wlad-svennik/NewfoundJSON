import WholeCost
import Padding
namespace Carry.Front.Tests
open Depth Depth.Fast

def nested : Nat → Pat
  | 0 => .bind []
  | n+1 => .tuple 1 (.next 0 (nested n) .endp)

def testPatterns : IO Unit := do
  let x : T := ⟨.arr,1,[],1⟩
  let f : T := ⟨.lam,2,[],3⟩
  let ev := {padded 0 with kids := [((x,0),[x,x])]}
  for n in [:9] do
    unless (pattern ev f x (nested n)).ok == patOK ev.table f (nested n) (.one [x]) do
      throw (IO.userError "shared row disagreement")
  let t := pattern ev f x (nested 48)
  unless t.ok && t.ticks < 10000 do throw (IO.userError "repeated path")
  let g := {f with k := .part}
  let a := {x with w := 2^256}
  let out := g.array a.w
  let z := {ev with answers := [((g,a),[out])], kids := [((g,0),[f])]}
  unless !(iterate z.table g a).ok do throw (IO.userError "untrusted map width")
  unless !(screen z.table {g with k := .select} a).ok do throw (IO.userError "untrusted Filter width")
  unless !(turns z.table {g with k := .reducer} x f a).ok do throw (IO.userError "untrusted Fold width")
  let vac := {z with kids := []}
  unless (iterate vac.table g a).ok do throw (IO.userError "empty map premise")
  unless !(fit z.table a .nil) do throw (IO.userError "untrusted array width")
  for k in [0,1,10,200] do
    let s := inspected (.atom 0 0) 0 (padded k)
    unless s.ok && s.ticks ≥ k do throw (IO.userError "padding")
  IO.println s!"Verified nested tuple depth 48 in {t.ticks} query steps, huge widths, empty premises and padding."

def testText : IO Unit := do
  let good := ["(x:=0; x=x+1; x)", "(s:=0;for row in [[1]] (for x in row (s=s+x));s)",
    "([a,b]:=[1,2];[a,b]=[b,a];[a,b])","(a:=0;b:=0;if true (a=1) else if false (b=2) else (a=3;b=4);[a,b])",
    "A := 10\nB := A + 5\nx := B\nx = x * 2\nx",
    "a := 3\nb := a + 4\na * b",
    "{[a, x]: k := x + 1; a * k + 1}",
    "{x := {z: z}; x}",
    "if true (10) else if false (20) else (30)", "(x:=5; if x <GT> 0 (x+1) else (0))",
    "(if:=4; else:=1; if - (else))", "{\"a\":{\"b\":7}}.a.b", "(m:={\"true\":1}; m.true)",
    "0","false", "1.02e+3", "\"\\uD83D\\uDE80\"","--a\r1","--a\r\n2","--x\n3",
    "x:=1;[y,z]:=[x,3]; x+y*z","{\"a\": 3, \"b\": 4, x:x}", "X:=1;Y:=X;[Y,X]",
    "1+2*3", "1 <LT> 2", "-(-2)", "{[x,[$y,z]]:x}", "<{x:x}> <{y:y}> 2", "[]", "{}"]
  let bad := ["(x=0;x)","(x:=0;for y in [2] (y=x);x)","(x:=0;for y in [2] (x=x+y);)",
    "(x:=0;if true ();x)","(x:=0;y:=0;if true (x:=1;y=x) else (x=2);y)",
    "if true (1)", "{\"a\":1}.", "{\"a\":1}.$x", "{\"a\":1}.1", ".a",
    "X := 1\n", "X = 1; X", "let x = 1 in x", "(x := 1 x)",
    "","--x","<","[1,]","[1,2","1 == 2 == 3","{\"a\":2,}","1.0e+","1.","$1",
    "\"\\uD800\"","\"\\uDD00\"","\"\\uD800\\u0000\"","\"\\u0x11\"","\"\\x\"",
    "[","x:=1;","X:=1;","{[]:1}","1e999999999999999999999"]
  for (samples,ok) in [(good,true),(bad,false)] do
    for s in samples do
      let res := Native.Text.parse s
      unless res.isOk == ok do throw (IO.userError s!"parser disagreement on {s}")
      if let .ok ts := Native.Text.lex s then
        let gas := Native.Text.budget ts
        unless (Native.Text.drive gas [.top] ts ([],[])).isSome do
          throw (IO.userError "budget exhausted")
  IO.println s!"{good.length} valid programs parsed, {bad.length} malformed inputs rejected."

#eval testPatterns
#eval testText
end Carry.Front.Tests
