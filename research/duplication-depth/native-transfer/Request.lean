import Gate
import Lean
set_option synthInstance.maxSize 512
open Lean
namespace Depth
deriving instance FromJson for K, T, Pattern, Expr, Evidence
end Depth
namespace Carry

structure Request where
  text : String
  keys : List String
  source : Depth.Expr
  depth : Nat
  evidence : Depth.Evidence
  deriving FromJson

def decode (line : String) : Except String Request := Json.parse line >>= fromJson?

def replay (line : String) : Option (Except String Bridge.E) := do
  let r ← (decode line).toOption
  runChecked r.keys r.text r.source r.depth r.evidence

theorem replay_sound {line answer} (h : replay line = some answer) :
    ∃ r, decode line = .ok r ∧ Native.evalText r.text = answer ∧
      Measured (countedText r.text) (allowanceFor r.text.utf8ByteSize) r.depth := by
  unfold replay at h
  cases he : decode line with
  | error => rw [he] at h; contradiction
  | ok r =>
    rw [he] at h
    have t := checked_transfer (keys:=r.keys) (src:=r.text) (e:=r.source) (d:=r.depth)
      (ev:=r.evidence) (answer:=answer) h
    obtain ⟨eq,_,_,_,_,_,_,_,cost⟩ := t
    exact ⟨r,rfl,eq,cost⟩
#print axioms replay_sound
end Carry
