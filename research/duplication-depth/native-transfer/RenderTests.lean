import PrintedWork
namespace Carry.Work.Tests
open Bridge

def checkOutput : IO Unit := do
  let k := "a\"b\\c\n🧭"
  let x := E.lit "str" "\x00\x08\x0c\n\r\tα🚀"
  let p := P.cons (.hi "x") (.cons (.lo "y") .nil)
  let xs := arr [x,.obj .nil,arr [x,.nil]]
  let pair := arr [xs,x]
  let obj := table [(k,x),("b",xs)] none
  let fb := table [(k,x)] (some (p,.v "x"))
  let values : List E := [.nil,.fn "Map",.ref "ABC" xs,.g "X",.v "y",.lit "int" "-9",
    .lam p (.ap (.fn "neg") (.lit "int" "-4")), .ap (.fn "neg") x, .ap (.fn "+") pair,
    .ap (.fn "XX") pair,.ap fb xs,fb,obj,xs,arr [xs,obj,fb],x]
  for v in values do
    for pretty in [true,false] do
      let b := build v pretty 0 false (leaf "")
      unless b.str == Native.render v pretty && scanTime v + b.time ≤ renderPrice (bytes v) do
        throw (IO.userError "rendered value or copy bound")
  IO.println "32 renderer checks passed, including nested objects, binders, operators and Unicode."
#eval checkOutput
end Carry.Work.Tests
