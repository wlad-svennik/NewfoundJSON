import IndexedGenerate
namespace Carry.Gen.Indexed.Tests
open Depth

def testIndex : IO Unit := do
  let x := reg 3 [1]
  let y := reg 4 [1]
  let r := field x 3 (sc 1)
  let xs := [result 1 [] x, r, field y 3 (sc 2), field x 4 y, r,
             result 1 [] y, reply x y y, duplicate y (-1), capture 3 1]
  let s := build xs
  unless port s (result 1 []) == [x,y] && port s (reply x y) == [y] &&
      port s (field x 3) == [sc 1,sc 1] && (port s (field x 2)).isEmpty &&
      project s [x,y,x] 3 == [sc 1,sc 2,sc 1] &&
      (collect [2,1,3,1,2]).1 == [3,1,2] do
    throw (IO.userError "index order or multiplicity")
  let extra := [r,field x 4 x,field x 4 x,result 1 [] (sc 20)]
  unless (install 8 1 s extra).rows == Gen.insertAll 8 1 xs extra do
    throw (IO.userError "insert or depth filter")
  IO.println "Checked duplicate rows, projection order, missing ports, history limits and insertion."

def testRuns : IO Unit := do
  let cases := [("let x=1 in [x,x]",1), ("let [x,[y,z]]=[1,[2,3]] in z",0),
     ("<<Fold> {[a,x]:a+x}> [0,[]]",0), ("<<Fold> {[a,x]:a+x}> [0,[1,2]]",1),
     ("<<Fold> {[[a,b],x]:[a+x,b+1]}> [[0,0],[2,3]]",1),
     ("<<Fold> {[a,x]:[a,x]}> [0,[1,2]]",1),
     ("<<Filter> Not> [true,false]",1), ("<<Filter> {x:x == x}> [1,2]",2),
     ("<<Map> {x:x}> [1,2]",1), ("<({} <Merge> {\"k\":1,x:[x,x]})> \"z\"",1),
     ("TWICE={$f:{$x:<$f> <$f> $x}}; <TWICE> TWICE",2)]
  for (src,d) in cases do
    let .ok (ds,x) := Native.Text.parse src | throw (IO.userError src)
    let y := wrap ds x
    let m := domain (bytes y)
    for k in [d,d+1,d-1] do
      let some r := propose src k | throw (IO.userError src)
      let (s,t) := saturate m k r.source.lower
      let (old,u) := Gen.saturate m k (Gen.rules r.source.lower m)
      unless old == some s.rows && t == u &&
          (generate src k).isSome == decide (d ≤ k) do
        throw (IO.userError s!"indexed round or acceptance at depth {k} on {src}")
  unless (generate "1+" 2).isNone do throw (IO.userError "syntax")
  IO.println "Checked indexed and list fixed points and counters, depth boundaries and syntax failure."

#eval testIndex
#eval testRuns
end Carry.Gen.Indexed.Tests
