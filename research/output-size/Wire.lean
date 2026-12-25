/- Compact payloads, excluding the CLI line terminator. All widths count the
   native renderer's UTF-8 bytes, including its exact JSON string escapes. -/
import Main
namespace Wire
open Bridge Native

theorem catBytes (a b : String) :
    (a ++ b).utf8ByteSize = a.utf8ByteSize + b.utf8ByteSize := by
  cases a with | mk xs =>
  cases b with | mk ys =>
  change String.utf8ByteSize.go (xs++ys) = String.utf8ByteSize.go xs + String.utf8ByteSize.go ys
  induction xs <;> simp only [List.nil_append,List.cons_append,String.utf8ByteSize.go] <;> omega


def keyCost : Option String → Nat
  | none => 0
  | some k => (quote k).utf8ByteSize + 2

def lastCost (tail close : Bool) : Nat := if tail && !close then 0 else 1
def opening (tail : Bool) : Nat := if tail then 0 else 1

def measure (e : E) (tail close : Bool := false) : Nat :=
  match e with
  | .lit k v => if k = "str" then (quote v).utf8ByteSize else v.utf8ByteSize
  | .nil => if tail then 0 else 2
  | .obj fs => 2 + measure fs true false
  | .cell k x xs =>
    opening tail + keyCost k + measure x false false +
    (match xs with
     | .nil => lastCost tail close
     | _ => 2 + measure xs true (!tail || close))
  | _ => 0

set_option maxHeartbeats 900000
local macro "lengths" : tactic => `(tactic|
  (simp only [measure,keyCost,lastCost,opening,catBytes,
    show "".utf8ByteSize = 0 from rfl, show ", ".utf8ByteSize = 2 from rfl,
    show ": ".utf8ByteSize = 2 from rfl, show "{".utf8ByteSize = 1 from rfl,
    show "}".utf8ByteSize = 1 from rfl, show "[".utf8ByteSize = 1 from rfl,
    show "]".utf8ByteSize = 1 from rfl, show "[]".utf8ByteSize = 2 from rfl,
    show "{}".utf8ByteSize = 2 from rfl, Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,Bool.false_eq_true,if_false,if_true] at *
    <;> omega))

theorem measured {e : E} (h : pureJSON e = true) (d : Nat) (tail close : Bool) (buf : String) :
    (render e false d tail buf close).utf8ByteSize = buf.utf8ByteSize + measure e tail close := by
  induction e generalizing d tail close buf <;> try cases h
  case lit k v =>
    by_cases hk : k = "str"
    · subst k; rw [render]; lengths
    · rw [render.eq_6 _ _ _ _ _ _ _ hk, measure, if_neg hk, catBytes]
  case nil => cases tail <;> rw [render] <;> lengths
  case obj fs ih =>
    by_cases he : fs = .nil
    · subst fs; rw [render]; lengths
    · rw [render.eq_10 _ _ _ _ _ _ he,catBytes,catBytes,ih h]; lengths
  case cell k x xs ix it =>
    simp only [pureJSON,Bool.and_eq_true] at h
    have noLam : ∀ (fs : E) (p : P) (b : E), none = (none : Option String) →
        x = fs.obj → xs = E.lam p b → False := by
      intro _ _ _ _ _ eq
      rw [eq] at h
      cases h.2
    by_cases he : xs = .nil
    · subst xs
      cases k <;> cases tail <;> cases close <;>
        first | (rw [render.eq_12 _ _ _ _ _ _ noLam]; simp only [Bool.not_true,Bool.not_false,
          Bool.true_and,Bool.false_and, Bool.false_eq_true, if_true,if_false,catBytes,ix h.1]; lengths)
              | (rw [render.eq_13]; simp only [Bool.not_true,Bool.not_false,
          Bool.true_and,Bool.false_and, Bool.false_eq_true, if_true,if_false,catBytes,ix h.1]; lengths)
    · cases k
      · rw [render.eq_14 _ _ _ _ _ _ _ he noLam,it h.2,catBytes,ix h.1,measure]
        cases tail <;> simp only [Bool.false_eq_true,if_true,if_false] <;>
          lengths
        exact he
      · rw [render.eq_15 _ _ _ _ _ _ _ _ he,it h.2,catBytes,ix h.1,measure]
        cases tail <;> simp only [Bool.false_eq_true,if_true,if_false] <;>
          lengths
        exact he

theorem closer (e : E) : measure e true false ≤ measure e true true := by
  induction e <;> simp only [measure] <;> try exact Nat.le_refl _
  case cell k x xs _ ih =>
    simp only [Bool.not_true,Bool.false_or]
    split <;> first | exact (by decide) | omega | (simp [lastCost])

theorem cheaper (e : E) (t c : Bool) : measure e t c ≤ measure e false false := by
  cases e <;> simp only [measure] <;> try exact Nat.le_refl _
  case nil => split <;> simp
  case cell k x xs =>
    have ih := closer xs
    cases t <;> cases c <;> simp [opening,lastCost] <;> split <;> omega

theorem data_id {v x} (p : pureJSON x = true) (r : Run .eval x v) : v = x := by
  induction x generalizing v <;> simp [pureJSON] at p
  case lit | nil => cases r; rfl
  case obj ih => cases r with | object h => rw [ih p h]
  case cell ix it => cases r with | cell h g => rw [ix p.1 h,it p.2 g]

theorem data_replace {x} (p : pureJSON x = true) (d : Dict) : replace d x = x := by
  induction x <;> simp [pureJSON] at p <;> simp [replace, *]

theorem data_link {x} (p : pureJSON x = true) (d : Defs) : link d x = x := by
  induction x <;> simp [pureJSON] at p <;> simp [link, *]

end Wire
