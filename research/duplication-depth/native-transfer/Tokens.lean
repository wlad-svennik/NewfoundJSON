import Growth
namespace Carry
open Bridge

def patternWidth : P → Nat
  | .hi x | .lo x => x.utf8ByteSize
  | .nil => 0
  | .cons l r => max (patternWidth l) (patternWidth r)

def keyWidth : Option String → Nat
  | none => 0
  | some k => k.utf8ByteSize

def width : E → Nat
  | .v x | .g x | .fn x => x.utf8ByteSize
  | .lit k s => max k.utf8ByteSize s.utf8ByteSize
  | .ref z y => max z.utf8ByteSize (width y)
  | .lam p b => max (patternWidth p) (width b)
  | .ap x y => max (width x) (width y)
  | .cell k x y => max (keyWidth k) (max (width x) (width y))
  | .nil => 0
  | .obj xs => width xs

def span : Bindings → E → Nat
  | [], x => width x
  | (z,y)::ds,x => max z.utf8ByteSize (max (width y) (span ds x))

/-- Exact UTF-8 contribution of the strings stored in an unfolded tree. -/
def pBytes : P → Nat
  | .hi x | .lo x => x.utf8ByteSize
  | .nil => 0
  | .cons l r => pBytes l + pBytes r
def content : E → Nat
  | .v x | .g x | .fn x => x.utf8ByteSize
  | .lit k s => k.utf8ByteSize + s.utf8ByteSize
  | .ref z y => z.utf8ByteSize + content y
  | .lam p b => pBytes p + content b
  | .ap x y => content x + content y
  | .cell k x y => keyWidth k + content x + content y
  | .nil => 0
  | .obj xs => content xs
end Carry
