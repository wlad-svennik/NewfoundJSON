import Span

/- Relative levels of the actual terms emitted by the native block parser.
   Each result applies for any cache of intervals for named globals. -/
namespace LevelSpan
open Bridge Native.Text

def withinBand (δ : Cache) (lo hi : Int) (e : E) : Prop :=
  lo ≤ (band δ e).1 ∧ (band δ e).2 ≤ hi

theorem assignment_levels (δ lo hi p body rhs) :
    withinBand δ lo hi (.ap (.lam p body) rhs) ↔
      lo ≤ 0 ∧ 1 ≤ hi ∧ withinBand δ lo hi body ∧ withinBand δ lo hi rhs := by
  simp only [withinBand,band,combine,down]
  omega

theorem block_levels (δ lo hi steps e) (l : lo ≤ 0) (u : 1 ≤ hi) :
    withinBand δ lo hi (restore steps e) ↔
      withinBand δ lo hi e ∧ ∀ z ∈ steps, withinBand δ lo hi z.2 := by
  induction steps generalizing e with
  | nil => simp [restore]
  | cons pair steps ih =>
    obtain ⟨p,rhs⟩ := pair
    simp only [restore,ih,assignment_levels,l,u,true_and,List.forall_mem_cons,and_assoc]

theorem state_levels (δ xs) : band δ (stateExpr xs) = (0,0) := by
  have a (ys : List String) :
      band δ (ys.foldr (fun x b => .cell none (.v x) b) .nil) = (0,0) := by
    induction ys with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons,band,ih]
      rfl
  unfold stateExpr
  split
  · rfl
  · exact a _

/-- The hidden Fold requires two extra levels. Both its input and all
    the steps in its body stay at the surrounding level. -/
theorem for_levels (δ lo hi item items b) :
    withinBand δ lo hi (loopTerm item items b) ↔
      lo ≤ 0 ∧ 2 ≤ hi ∧ withinBand δ lo hi items ∧
      ∀ z ∈ b.steps, withinBand δ lo hi z.2 := by
  have t : withinBand δ lo hi (loopTerm item items b) ↔
      lo ≤ 0 ∧ 2 ≤ hi ∧ withinBand δ lo hi items ∧
      withinBand δ lo hi (restore b.steps (stateExpr b.writes)) := by
    simp only [withinBand,loopTerm,arr,List.foldr_cons,List.foldr_nil,band,
      state_levels,combine,down]
    omega
  rw [t]
  by_cases l : lo ≤ 0
  · by_cases u : 2 ≤ hi
    · have v : 1 ≤ hi := by omega
      rw [block_levels _ _ _ _ _ l v]
      have a : withinBand δ lo hi (stateExpr b.writes) := by
        rw [withinBand,state_levels]
        exact ⟨l,by dsimp;omega⟩
      simp only [a,true_and]
    · simp [u]
  · simp [l]

theorem loop_in_block (δ lo hi outer item items b e) (l : lo ≤ 0) (u : 2 ≤ hi) :
    withinBand δ lo hi (restore (closeLoop outer item items b).steps e) ↔
      withinBand δ lo hi (restore outer.steps e) ∧ withinBand δ lo hi items ∧
      ∀ z ∈ b.steps, withinBand δ lo hi z.2 := by
  have v : 1 ≤ hi := by omega
  simp only [closeLoop,block_levels _ _ _ _ _ l v,List.forall_mem_cons,for_levels,l,u,true_and]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

/-- Conditional block updates use `If` one level up and keep the guard and
    all steps in both branches at the surrounding level. -/
theorem if_levels (δ lo hi cond b1 b2 ws) :
    withinBand δ lo hi (branchTerm cond b1 b2 ws) ↔
      lo ≤ 0 ∧ 1 ≤ hi ∧ withinBand δ lo hi cond ∧
      (∀ z ∈ b1.steps, withinBand δ lo hi z.2) ∧
      (∀ z ∈ b2.steps, withinBand δ lo hi z.2) := by
  have t : withinBand δ lo hi (branchTerm cond b1 b2 ws) ↔
      lo ≤ 0 ∧ 1 ≤ hi ∧ withinBand δ lo hi cond ∧
      withinBand δ lo hi (restore b1.steps (stateExpr ws)) ∧
      withinBand δ lo hi (restore b2.steps (stateExpr ws)) := by
    simp only [withinBand,branchTerm,arr,List.foldr_cons,List.foldr_nil,band,
      state_levels,combine,down]
    omega
  rw [t]
  by_cases l : lo ≤ 0
  · by_cases u : 1 ≤ hi
    · rw [block_levels _ _ _ _ _ l u, block_levels _ _ _ _ _ l u]
      have a : withinBand δ lo hi (stateExpr ws) := by
        rw [withinBand,state_levels]
        exact ⟨l,by dsimp;omega⟩
      simp only [a,true_and]
    · simp [u]
  · simp [l]

theorem branch_in_block (δ lo hi outer cond b1 b2 e) (l : lo ≤ 0) (u : 1 ≤ hi) :
    withinBand δ lo hi (restore (closeBranch outer cond b1 b2).steps e) ↔
      withinBand δ lo hi (restore outer.steps e) ∧ withinBand δ lo hi cond ∧
      (∀ z ∈ b1.steps, withinBand δ lo hi z.2) ∧
      (∀ z ∈ b2.steps, withinBand δ lo hi z.2) := by
  simp only [closeBranch,block_levels _ _ _ _ _ l u,List.forall_mem_cons,if_levels,l,u,true_and]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

/-- Expression-position `if cond (a) else (b)` lowers to `<If> [cond, a, b]`,
    using `If` one level up while keeping `cond`, `a`, and `b` at the surrounding level. -/
theorem if_expr_levels (δ lo hi cond a b) :
    withinBand δ lo hi (.ap (.fn "If") (arr [cond, a, b])) ↔
      lo ≤ 0 ∧ 1 ≤ hi ∧ withinBand δ lo hi cond ∧
      withinBand δ lo hi a ∧ withinBand δ lo hi b := by
  simp only [withinBand,arr,List.foldr_cons,List.foldr_nil,band,combine,down]
  omega

/-- Postfix `e.field` lowers to `<e> "field"`, visiting `e` one level up (`depth - 1`). -/
theorem dot_field_levels (δ lo hi e field) :
    withinBand δ lo hi (.ap e (.lit "str" field)) ↔
      lo ≤ 0 ∧ 0 ≤ hi ∧ withinBand δ (lo - 1) (hi - 1) e := by
  simp only [withinBand,band,combine,down]
  omega

#print axioms loop_in_block
#print axioms branch_in_block
#print axioms if_expr_levels
#print axioms dot_field_levels
end LevelSpan
