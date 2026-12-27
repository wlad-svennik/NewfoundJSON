import Work
import Promotion

/- Principal results for fixed checked programs with an external data
   parameter INPUT, including Fold, Filter, {e}, Keys and Join. -/
namespace Hierarchy
open Bridge LevelSpan

/-- At most H-1 exponentials, with subtraction truncated at zero. -/
theorem span_upper {ds t} (sc : accepts known ds t = true) (rg : regular ds t) :
    ∃ p, Poly p ∧ ∀ {x v w}, pureJSON x = true → Execution (initial x) ds t v w →
      let b := tower (fast zero ds t - 1) (p (sz x))
      sz v ≤ b ∧ w ≤ b :=
  upper (h:=fast zero ds t - 1) sc rg (by omega)

private theorem link_data {x} (p : pureJSON x = true) : link emptyDefs x = x := by
  induction x <;> simp [pureJSON] at p
  case cell l r => rw [link,l p.1,r p.2]
  case obj l => rw [link,l p]
  all_goals rfl

/-- Instantiate the existing executable soundness result. The input
    literal is supplied as the leading definition. Its size varies and
    its internal levels are excluded from the span of the fixed source.
    w counts named rules and emitted keys after binding the input. -/
theorem native_bound {ds t} (sc : accepts known ds t = true) (rg : regular ds t) :
    ∃ p, Poly p ∧ ∀ {x v}, pureJSON x = true →
      Native.run (("INPUT",x)::ds) t = .ok v →
      ∃ w, Execution (initial x) ds t v w ∧
        let b := tower (fast zero ds t - 1) (p (sz x))
        sz v ≤ b ∧ w ≤ b := by
  obtain ⟨p,h,b⟩ := span_upper sc rg
  refine ⟨p,h,?_⟩
  intro x v a r
  cases (Native.run_sound r).2.1 with
  | more u e =>
    rw [link_data a] at u
    obtain ⟨_,s⟩ := measure u
    obtain rfl := ((pure_val a).again s).1
    obtain ⟨w,t⟩ := counted.mp e
    exact ⟨w,t,b a t⟩

namespace Witness
def folds : E → Nat
  | .fn op => if op = "Fold" then 1 else 0
  | .obj a | .lam _ a | .ref _ a => folds a
  | .ap a b | .cell _ a b => folds a + folds b
  | _ => 0

theorem one_fold (k) : folds (term k) = 1 := by
  have s : ∀ j, folds (seed j) = 0 := by intro j; cases j <;> rfl
  have h : ∀ j e, folds (applyDown j e) = folds e := by
    intro j
    induction j with
    | zero => intro e; rfl
    | succ j ih => intro e; rw [applyDown,ih,folds,s,Nat.add_zero]
  cases k with
  | zero => rfl
  | succ j => rw [term,h]; cases j <;> rfl

/-- For each k the same single-fold source works on every array.
    Even a different algorithm returning that tree must spend at
    least this many events, by leaves_le_events. -/
theorem sharp (k : Nat) :
    folds (term k) = 1 ∧ fast zero [] (term k) = k+2 ∧
    Defines (k+2) (bigTree k) ∧ ¬ Defines (k+1) (bigTree k) ∧
    ∀ xs, pureJSON (arr xs) = true →
      ∃ w, Execution (initial (arr xs)) [] (term k) (bigTree k xs) w ∧
        leaves (bigTree k xs) = tower (k+1) xs.length ∧ tower (k+1) xs.length ≤ w := by
  refine ⟨one_fold k,span_exact k,witness_in k,witness_out k,?_⟩
  intro xs p
  obtain ⟨w,t⟩ := counted.mp (computes k xs p)
  exact ⟨w,t,exact_leaves k xs.length,work_floor t⟩

/-- Eventually the single-fold program spends more events and returns
    more data on the same flat inputs than any fixed lower-span program.
    The threshold may depend on that program. -/
theorem dominates {k ds e} (sc : accepts known ds e = true) (rg : regular ds e)
    (l : fast zero ds e ≤ k+1) :
    ∃ N, ∀ n ≥ N, ∃ w,
      Execution (initial (arr (sample n))) [] (term k) (bigTree k (sample n)) w ∧
      ∀ v u, Execution (initial (arr (sample n))) ds e v u →
        sz v < sz (bigTree k (sample n)) ∧ u < w := by
  obtain ⟨p,pp,q⟩ := upper sc rg l
  have poly := pp.sub (Poly.add (.mul .input (.const (sz z + 1))) (.const 1))
  obtain ⟨N,s⟩ := eventually_separates poly k
  refine ⟨N,?_⟩
  intro n a
  obtain ⟨w,t⟩ := counted.mp (computes k _ (sample_ok n))
  have b := work_floor t
  rw [sample,List.length_replicate] at b
  refine ⟨w,t,?_⟩
  intro v u j
  obtain ⟨r,h⟩ := q (sample_ok n) j
  rw [sample_size] at r h
  exact ⟨Nat.lt_of_le_of_lt r (Nat.lt_of_lt_of_le (s n a) (result_large k n)),
    Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le (s n a) b)⟩
end Witness

#print axioms counted
#print axioms limit_execution
#print axioms keys_cost
#print axioms join_size
#print axioms Paid.repeatGround
#print axioms span_upper
#print axioms native_bound
#print axioms Witness.sharp
#print axioms Witness.dominates
#print axioms hierarchy
end Hierarchy
