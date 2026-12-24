import Theorem

namespace Depth

structure Evidence where
  n : Nat
  d : Nat
  keys : List Nat
  res : List ((Nat × H) × Port)
  kids : List ((T × Nat) × Port)
  answers : List ((T × T) × Port)
  copies : List (T × Int)
  merges : List (T × T)
  free : List (Nat × List Nat)
  root : Port

def Evidence.table (a : Evidence) : C where
  n := a.n
  d := a.d
  keys := a.keys
  res i h := (a.res.lookup (i,h)).getD []
  kid t i := if t.k = .lam then (a.res.lookup (i,t.h)).getD []
             else (a.kids.lookup (t,i)).getD []
  ret f x := (a.answers.lookup (f,x)).getD []
  calls := a.answers.map Prod.fst
  copies := a.copies
  merges := a.merges
  captures i := (a.free.lookup i).getD []

def verify (s : Source) (d : Nat) (a : Evidence) := accept s d a.table a.root

theorem verified {s : Source} {d} {a : Evidence} (h : verify s d a = true) :
    Acc (fun y x => Step s.program x y) (s.expr.label []) ∧
    ∀ m v, Run s.program (s.expr.label []) m v →
      Has a.table v a.root ∧ v.depth ≤ d ∧ v.units + m ≤ budget s.size d ∧
      v.raw + 4*m ≤ 4*budget s.size d := sound h

#print axioms verified
end Depth
