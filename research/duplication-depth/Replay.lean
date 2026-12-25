import Certified
import Lean
set_option synthInstance.maxSize 512
open Lean
namespace Depth
deriving instance FromJson for K, T, Pattern, Expr, Evidence

structure Request where
  source : Expr
  depth : Nat
  evidence : Evidence
  deriving FromJson

def decode (text : String) : Except String Request := Json.parse text >>= fromJson?

def replay (text : String) : Bool :=
  match decode text with
  | .ok r => check r.source r.depth r.evidence
  | .error _ => false

theorem replay_sound {text : String} (h : replay text = true) :
    ∃ r, decode text = .ok r ∧ Safe r.source r.depth := by
  unfold replay at h
  split at h
  · rename_i r hr
    exact ⟨r,hr,safe_of_check h⟩
  · contradiction
#print axioms replay_sound

def diagnose (r : Request) : String := Id.run do
  let c := r.evidence.table
  let s := r.source.lower
  if c.d != r.depth then return "wrong depth"
  if c.n > s.size || s.expr.units > s.size then return "width or reserve too large"
  if !decide (copiesOK c) then return "copy obligations"
  if !decide (mergesOK c) then return "merge obligations"
  for (f,a) in c.calls do
    if !(Fast.call s.program r.evidence f a).ok then return s!"invalid call {repr f} on {repr a}"
  return "entry expression"
end Depth
