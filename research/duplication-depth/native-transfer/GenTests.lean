import SourceTime
namespace Carry.Gen.Tests

def examples : IO Unit := do
  let good := [("42",0), ("{}",0), ("{[x,[$y,z]]:x}",0),
    ("let [a,[b,c]]=[1,[2,3]] in a+b+c",0),
    ("A=1; B={x:A}; [B,B]",1), ("<{\"x\":true,z:z}> \"absent\"",0),
    ("<<Map> {x:x+1}> [1,2,3]",1), ("<<Map> {x:x}> []",0),
    ("<<Map> {x: <<Map> {y:x}> [0,0]}> [0,0]",2),
    ("<<Fold> {[a,x]:a+x}> [0,[]]",0), ("<<Fold> {[a,x]:a+x}> [0,[1,2]]",1),
    ("<<Fold> {[[a,b],x]:[a+x,b+1]}> [[0,0],[2,3]]",1),
    ("<<Fold> {[[a,b],x]:[b,a+b]}> [[0,1],[0,0]]",2),
    ("<<Fold> {[a,x]:a+a}> [1,[0,0]]",2),
    ("<<Fold> {[[a,b],x]:[b,a+b*2]}> [[0,1],[0,0]]",2),
    ("<<Fold> {[a,x]:a*x+1}> [2,[3,4]]",1),
    ("<<Fold> {[a,x]:a*(x+1)+1}> [2,[3,4]]",1),
    ("<<Fold> {[a,x]:let [y,k]=[a,x+1] in y*k+1}> [2,[3,4]]",1),
    ("<<Fold> {[a,x]:a*(x+1)+a}> [2,[3,4]]",2),
    ("<<Fold> {[a,x]:[a,x]}> [0,[1,2]]",1),
    ("<<Filter> Not> []",0), ("F=Filter; <<F> Not> [false,true]",1),
    ("<<Map> <Filter> Not> [[true,false],[false]]",2),
    ("let [x]=<<Filter> Not> [true,false] in [x,x]",2),
    ("<3> 4",0), ("1/0",0)]
  for (s,d) in good do
    let some r := generate s d | throw (IO.userError s!"failed to generate {s}")
    unless r.text == s && r.depth == d && Depth.check r.source d r.evidence do
      throw (IO.userError "bad proposal")
    let .ok (ds,x) := Native.Text.parse s | throw (IO.userError "missing syntax")
    let y := wrap ds x
    let m := domain (bytes y)
    let f := rules r.source.lower m
    let db := dataBase d y
    unless step m d f db == db do throw (IO.userError "unstable result")
  let bad := [("<<Fold> {[a,x]:let y=a+1 in y*y}> [2,[1,2]]",6),
              ("<<Fold> {[a,x]:a*a+1}> [2,[1,2]]",6),
              ("<<Fold> {[a,x]:a*(a+1)+1}> [2,[3,4]]",6),
              ("<<Fold> {[a,x]:let x=a+1 in a*x+1}> [2,[3,4]]",6),
              ("<<Fold> {[a,x]:a*a}> [2,[1,2]]",3),
              ("<<Fold> {[a,x]:a+x}> [0,[1,2]]",0), ("<Fold> {z:z}",1),
              ("DUP={y:[y,y]}; <<Fold> {[a,x]:<DUP> a}> [0,[1,2]]",2),
              ("let x=3 in [x,x]",0), ("<<Map> {x:x}> [1,2]",0),
              ("<<Filter> Not> [true]",0), ("<<Filter> {x:x == x}> [0]",1),
              ("let x=2; x=x*x; x=x*x in x",1), ("x",1),("1+",3)]
  for (s,d) in bad do
    if (generate s d).isSome then throw (IO.userError s!"unexpected certificate {s}")
  IO.println s!"Checked {good.length} generated certificates and fixed points, {bad.length} refusals."

def lexical : IO Unit := do
  for n in [1,5,20,200,2000] do
    let t := String.mk (List.replicate n '2')
    for src in [t,"--"++t,"<"++t,"{\""++t++"\":1}",t++".0", t++"e-1000000",
                String.intercalate "+" (List.replicate n "1")] do
      if Front.syntaxCost src > Front.syntaxPrice src.utf8ByteSize then
        throw (IO.userError "syntax cost")
      if let .ok ts := Native.Text.lex src then
        unless Native.Text.volume ts ≤ 8*src.utf8ByteSize do throw (IO.userError "token volume")
  IO.println "Checked linear syntax accounting on long single tokens, comments and operator chains."

#eval examples
#eval lexical
end Carry.Gen.Tests
