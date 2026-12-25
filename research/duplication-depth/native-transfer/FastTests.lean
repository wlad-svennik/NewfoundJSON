import FastPath
open Carry Carry.Gen Depth

namespace Carry.Quick.Tests

def checkExamples : IO Unit := do
  let twice := "TWICE={$f:{$x:<$f> <$f> $x}}; "
  let cases := [(twice ++ "<TWICE> TWICE",2), (twice ++ "<<TWICE> {x:x+1}> 0",1),
    ("let x=1 in [x,x]",1), ("<<Map> {y:[y,y]}> [1,2]",1),
    ("<<Map> {x: <<Map> {y:x}> [0,0]}> [0,0]",2),
    ("<<Fold> {[a,x]:a+x}> [0,[]]",0), ("<<Fold> {[a,x]:a+x}> [0,[1,2]]",1),
    ("<<Fold> {[[a,b],x]:[a+x,b+1]}> [[0,0],[2,3]]",1),
    ("<<Fold> {[a,x]:[a,x]}> [0,[1,2]]",1),
    ("<<Fold> {[a,x]:a*(x+1)+1}> [2,[3,4]]",1),
    ("<<Fold> {[[a,b],x]:[b,a+b*(x+1)]}> [[0,1],[3,4]]",2),
    ("<<Filter> Not> []",0), ("<<Filter> Not> [false]",1),
    ("<<Filter> Not> <<Filter> Not> [true,false]",2),
    ("let [[$flag,$f]]=<<Filter> {[$yes,$g]:$yes}> [[false,{x:x}],[true,<Filter> Not]] in {<$f> [false,true]}",2),
    ("let [x,[y,z]]=[1,[2,3]] in [x,y,z]",0),
    ("<({} <Merge> {\"k\":1,x:[x,x]})> \"missing\"",1),
    ("M={\"k\":{\"a\":0}} <Merge> {\"k\":{\"cb\":{y:[y,y]}}}; <<<M> \"k\"> \"cb\"> 4",1),
    ("A=1; B={x:A}; [B,B]",1)]
  for (text,d) in cases do
    let .ok (ds,x) := Native.Text.parse text | throw (IO.userError text)
    let y := wrap ds x
    let m := domain (bytes y)
    for k in [d,d+1,d-1] do
      let r := Quick.proposeTree text k y
      let a := Incremental.infer m k r.source.lower
      let b := (Indexed.saturate m k r.source.lower).1
      unless a.rows == b.rows && (FastCheck.validate r).isSome == (Front.validate r).isSome &&
          (FastCheck.validate r).isSome == decide (d ≤ k) do
        throw (IO.userError s!"incremental mismatch {text} at {k}")
  unless (Quick.generate "1+" 1).isNone do throw (IO.userError "syntax refusal")
  IO.println s!"Checked incremental table order and depth boundaries for {cases.length * 3} runs, plus invalid syntax."

def checkEvidence : IO Unit := do
  let some r := Quick.propose "A={\"x\":1}; [<A> \"x\",<A> \"y\"]" 1
    | throw (IO.userError "missing request")
  let a := r.evidence
  let some (k,p) := a.kids.head? | throw (IO.userError "missing kid")
  let some (i,_) := a.res.head? | throw (IO.userError "missing result")
  let some (j,_) := a.answers.head? | throw (IO.userError "missing call")
  let bad := [a, {a with kids := (k,[]) :: a.kids}, {a with kids := a.kids ++ [(k,[])]},
     {a with res := (i,[]) :: a.res}, {a with answers := (j,[]) :: a.answers},
     {a with keys := []}, {a with keys := a.keys ++ a.keys},
     {a with free := [(1,[7]),(1,[])]}, {a with copies := [(sc 1,3)]},
     {a with merges := [(k.1,k.1)]}, {a with root := []}, {a with d := 0}]
  for v in bad do
    let z := {r with evidence := v}
    unless (FastCheck.validate z).isSome == (Front.validate z).isSome do
      throw (IO.userError "mismatched verification")
  unless (FastCheck.table {a with kids := (k,[]) :: a.kids}).kid k.1 k.2 == [] &&
      (FastCheck.table {a with kids := a.kids ++ [(k,[])]}).kid k.1 k.2 == p do
    throw (IO.userError "duplicate handling")
  IO.println "Compared 12 evidence variants including shadowed rows and missing keys."

#eval checkExamples
#eval checkEvidence
end Carry.Quick.Tests
