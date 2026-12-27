/- Why arbitrary array concatenation is outside the language.

   The AST below assigns a hypothetical primitive the ordinary application
   levels. The value calculation uses List.append and List.foldl directly.
   No rule is added to Bridge.Run. The separation result is about the
   actual language, including Keys and Join. -/
import Hierarchy

namespace Hierarchy.ConcatBoundary
open Bridge LevelSpan Witness

def stage (items : E) : E :=
  let copyTwice := step (fun a => .ap (.fn "Concat") (arr [a,a]))
  .ap (.ap (.fn "Fold") copyTwice) (arr [arr [z],items])

def twoLoops := stage (stage (.g "INPUT"))

theorem levels : accepts known [] twoLoops = true ∧ regular [] twoLoops ∧
    fast zero [] twoLoops = 2 := by
  refine ⟨by decide,?_,rfl⟩
  simp [twoLoops,stage,step,arr,z,regular,Regular,Spine]

/-- Interpret one stage as the ordinary left fold over flat lists. -/
def doubleOver (xs : List E) := xs.foldl (fun acc _ => acc ++ acc) [z]

theorem stage_length (xs : List E) : (doubleOver xs).length = 2 ^ xs.length := by
  suffices ∀ a : List E, (xs.foldl (fun acc _ => acc ++ acc) a).length =
      2 ^ xs.length * a.length by simpa [doubleOver] using this [z]
  induction xs with
  | nil => intro a; simp
  | cons x xs ih =>
    intro a
    rw [List.foldl_cons,ih,List.length_append,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul]

def flat (xs : List E) := arr (doubleOver (doubleOver xs))

theorem flat_length (xs : List E) : ar (flat xs) = 2 ^ (2 ^ xs.length) := by
  rw [flat,ar_arr,stage_length,stage_length]

/-- Even a different algorithm at span two cannot return this flat result
    on all inputs. The argument only needs arrays of zero literals. -/
theorem outside : ¬ Defines 2 flat := by
  rintro ⟨ds,e,sc,rg,l,run⟩
  obtain ⟨p,pp,b⟩ := output_bound (h:=1) sc rg l
  obtain ⟨n,h⟩ := separates (pp.sub (.add (.mul .input (.const (sz z + 1))) (.const 1))) 1
  have u := b (sample_ok n) (run _ (sample_ok n)).2
  rw [sample_size] at u
  have v := Nat.le_trans (ar_le _) u
  rw [flat_length,sample,List.length_replicate] at v
  exact Nat.not_lt_of_le v h

/-- A contrast with the quadratic string in the Join example. A flat
    array of one zero per ordered pair of positions is impossible even
    with arbitrarily many levels. -/
def squareArray (xs : List E) := arr (List.replicate (xs.length * xs.length) z)

theorem no_square (H : Nat) : ¬ Defines H squareArray := by
  rintro ⟨ds,e,sc,rg,_,run⟩
  obtain ⟨k,b⟩ := output_arity sc rg
  let n := (sz z + 1) + (k + 2)
  have l := b (sample_ok n) (run _ (sample_ok n)).2
  rw [squareArray,ar_arr,List.length_replicate,sample_size,sample,List.length_replicate] at l
  have big : k + 2 ≤ n * (k + 2) := Nat.le_mul_of_pos_left _ (by unfold n; omega)
  have eq : n * n = n * (sz z + 1) + n * (k + 2) := Nat.mul_add _ _ _
  omega

#print axioms output_arity
#print axioms no_square
#print axioms levels
#print axioms flat_length
#print axioms outside
end Hierarchy.ConcatBoundary
