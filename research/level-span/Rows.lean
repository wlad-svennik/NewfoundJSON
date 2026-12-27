/- The ordinary fragment already builds rows of zeros. The only new
   operation in the quadratic example will be the final flatten. -/
import ConcatBoundary

namespace Hierarchy.SafeFlatten
open Bridge Phase LevelSpan Witness

def mapInput (name : String) (body : E) :=
  E.ap (.ap (.fn "Map") (.lam (.lo name) body)) (.g "INPUT")

/-- <<Map> {x: <<Map> {y: 0}> INPUT}> INPUT -/
def rowsExpr : E := mapInput "x" (mapInput "y" z)

theorem rows_checked : accepts known [] rowsExpr = true ∧
    regular [] rowsExpr ∧ fast zero [] rowsExpr = 2 := by
  refine ⟨by decide,?_,rfl⟩
  simp [regular,Regular,rowsExpr,mapInput,z]

theorem mapConstant {b v : E} (name : String) (closed : inScope [] b = true)
    (run : Run eval b v) {xs : List E} (p : pureJSON (arr xs) = true) :
    Run eval (arr (xs.map (E.ap (.lam (.lo name) b))))
      (arr (List.replicate xs.length v)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp p
    have c := data_closed hx
    have one : Run eval (.ap (.lam (.lo name) b) x) v := by
      refine .strict .lambda c.2 (.beta (bs:=[(name,x)]) ?_ ?_)
      · simp [bindArgs,c.1,hx]
      · rw [closed_sub closed _ (by simp)]
        exact run
    exact .cell one (ih ht)

theorem mapInput_run (name : String) {xs : List E} (p : pureJSON (arr xs) = true)
    {b v : E} (closed : inScope [] (link (initial (arr xs)) b) = true)
    (run : Run eval (link (initial (arr xs)) b) v) :
    Run eval (link (initial (arr xs)) (mapInput name b))
      (arr (List.replicate xs.length v)) := by
  exact .strict (.strict .builtin .lambda (.partialMap rfl))
    (.global (data_closed p).2) (.map (mapConstant name closed run p))

theorem rows_trace {xs : List E} (p : pureJSON (arr xs) = true) :
    ∃ w, T eval (link (initial (arr xs)) rowsExpr)
      (arr ((List.replicate xs.length (List.replicate xs.length z)).map arr)) w := by
  rw [List.map_replicate]
  apply measure
  have c : inScope [] (link (initial (arr xs)) (mapInput "y" z)) = true := by
    exact Bool.and_eq_true_iff.mpr ⟨rfl,(data_closed p).1⟩
  exact mapInput_run "x" p c (mapInput_run "y" p (b:=z) rfl .literal)

theorem rows_flatten (m n : Nat) :
    (List.replicate m (List.replicate n z)).flatten = List.replicate (m*n) z :=
  List.flatten_replicate_replicate

#print axioms rows_checked
#print axioms rows_trace
#print axioms rows_flatten
end Hierarchy.SafeFlatten
