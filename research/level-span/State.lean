import Upper

/- A store semantics for sequences of block assignments. The parser
   represents each loop as a single binding with a Fold on its right.
   The store contains closed values. Each right-hand side sees the old
   store, then a single pattern match updates all its targets. -/
namespace Hierarchy.State
open Bridge Native.Text

def execute (σ : Defs) (d : Dict) : List (P × E) → E → E → Prop
  | [], e, v => Run .eval (replace d (link σ e)) v
  | (p,rhs)::rest, e, v => ∃ a bs,
      Run .eval (replace d (link σ rhs)) a ∧ bindArgs p a = some bs ∧
      execute σ (extendD p d bs) rest e v

theorem updated {d p a bs} (f : fits d) (m : bindArgs p a = some bs) :
    fits (extendD p d bs) := by
  intro x y h
  unfold extendD combineD at h
  cases z : hide (names p) d x with
  | none => rw [z] at h; exact (binding m nilEnv).2.1 x y h
  | some t => rw [z] at h; cases h; exact hide_fits f _ x _ z

theorem assign {p body rhs v} :
    Run .eval (.ap (.lam p body) rhs) v ↔
      ∃ a bs, Run .eval rhs a ∧ bindArgs p a = some bs ∧
        Run .eval (replace (dict bs) body) v := by
  constructor
  · intro r
    cases r with
    | lazy _ h _ => cases h
    | strict l r c =>
      cases l
      generalize eq : E.lam p body = x at c
      cases c with
      | beta m t => cases eq; exact ⟨_,_,r,m,t⟩
      | _ => first | contradiction | (unfold table at eq;split at eq <;> contradiction)
  · rintro ⟨a,bs,r,m,t⟩
    exact .strict .lambda r (.beta m t)

theorem last (steps p rhs e) :
    restore (steps ++ [(p,rhs)]) e = .ap (.lam p (restore steps e)) rhs := by
  induction steps generalizing e with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨q,x⟩ := a
    rw [List.cons_append,restore,restore]
    exact ih _

/-- Reading and updating a store in source order agrees in both directions
    with executing the nested applications emitted by the block parser. -/
theorem store_iff (σ d steps e v) (f : fits d) :
    execute σ d steps e v ↔
      Run .eval (replace d (link σ (restore steps.reverse e))) v := by
  induction steps generalizing d with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨p,rhs⟩ := x
    rw [execute,List.reverse_cons,last,link,link,replace,replace,assign]
    constructor
    · rintro ⟨a,bs,r,m,u⟩
      refine ⟨a,bs,r,m,?_⟩
      rw [twice_sub _ (hide_fits f _)]
      exact (ih _ (updated f m)).mp u
    · rintro ⟨a,bs,r,m,u⟩
      rw [twice_sub _ (hide_fits f _)] at u
      exact ⟨a,bs,r,m,(ih _ (updated f m)).mpr u⟩

theorem block_iff (σ b e v) :
    execute σ void (Block.steps b).reverse e v ↔
      Run .eval (link σ (restore b.steps e)) v := by
  rw [store_iff _ _ _ _ _ (by intro _ _ _;contradiction),List.reverse_reverse,blank_sub]

#print axioms block_iff
end Hierarchy.State
