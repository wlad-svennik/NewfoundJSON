/- Charge every surviving literal to a named evaluation event. The merge
   argument reuses the generic overlay estimate with zero cost for keys. -/
import Strict

namespace Hierarchy
open Bridge Phase Overlay

/-- Literal occurrences in the expanded data part of a value.
    Bodies of unevaluated lambdas and partially applied operators are opaque. -/
def leaves : E → Nat
  | .lit .. => 1
  | .cell _ a b => leaves a + leaves b
  | .obj a => leaves a
  | _ => 0

private def freeKey (_ : String) := 0

private theorem pack (xs) : leaves (fields xs) = cost leaves freeKey xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,x⟩ := p
    change leaves (.cell _ _ (fields xs)) = _
    simp only [leaves,ih,cost,freeKey,Nat.zero_add]

private theorem unpack_le (e) : cost leaves freeKey (unpack e) ≤ leaves e := by
  induction e <;> try exact Nat.zero_le _
  case cell k x y _ ih =>
    cases k <;> simp only [unpack,cost,leaves,freeKey] <;> omega

private theorem clean (xs : Fields) : Clean (fun _ => True) xs := fun _ _ => trivial

private theorem safe (n) : Safe leaves (fun _ => True) (nested n) := by
  induction n with
  | zero => intro x y _ h; exact ⟨h,Nat.le_add_left ..⟩
  | succ n ih =>
    intro x y p q
    cases x <;> cases y <;> try exact ⟨q,Nat.le_add_left ..⟩
    case obj.obj x y =>
      have h := (scan_size (fee:=freeKey) ih (clean (unpack x)) (clean (unpack y))).2
      refine ⟨trivial,?_⟩
      rw [nested,leaves,leaves,leaves,pack]
      exact Nat.le_trans h (Nat.add_le_add (unpack_le x) (unpack_le y))

private theorem merge_le (n xs ys f g) :
    leaves (deepMerge n xs ys f g) ≤ leaves (arr [table xs f,table ys g]) := by
  have h : cost leaves freeKey (scan (nested n) xs ys) ≤ cost leaves freeKey xs + cost leaves freeKey ys :=
    (scan_size (fee:=freeKey) (safe n) (clean xs) (clean ys)).2
  cases f <;> cases g <;> simp only [arr,List.foldr_cons,List.foldr_nil,deepMerge,table,Option.or,leaves,pack] <;> omega

private theorem find_le {k xs v} (p : findLast k xs = some v) :
    leaves v ≤ leaves (fields xs) := by
  have m := find_mem p
  clear p
  induction xs with
  | nil => cases m
  | cons z zs ih =>
    change leaves v ≤ leaves (.cell _ z.2 (fields zs))
    rw [leaves]
    rcases List.mem_cons.mp m with h|l
    · subst z;exact Nat.le_add_right ..
    · exact Nat.le_trans (ih l) (Nat.le_add_left ..)

private def lazyHead : E → Bool
  | .fn s => s ∈ ["If","And","Or"]
  | _ => false

/-- Strict calls can return data already paid for by argument evaluation.
    A lazy call receives syntax, so it has no such credit. -/
private def credit : Phase → E → Nat
  | .call,.ap f a =>
    if lazyHead f then 0 else leaves f + leaves a
  | _,_ => 0

private theorem credit_le (f a) : credit .call (.ap f a) ≤ leaves f + leaves a := by
  rw [credit];split <;> omega

private theorem sublist_le {ys xs : List E} (s : ys.Sublist xs) :
    leaves (arr ys) ≤ leaves (arr xs) := by
  induction s with
  | slnil => exact Nat.le_refl _
  | cons _ _ i => exact Nat.le_trans i (Nat.le_add_left ..)
  | cons₂ _ _ i => exact Nat.add_le_add_left i _

private theorem key_leaves (xs) : leaves (keyArray xs) = (keyNames xs).length := by
  unfold keyArray
  induction keyNames xs with
  | nil => rfl
  | cons k ks ih =>
    change 1 + leaves (arr (ks.map (E.lit "str"))) = ks.length + 1
    omega

private theorem events {p e v w} (r : T p e v w) : leaves v ≤ w + credit p e := by
  induction r with
  | @strict _ f _ _ a _ _ _ _ _ _ u v s =>
    have := credit_le f a
    simp only [credit,Nat.add_zero] at u v ⊢
    omega
  | lazy l _ _ _ t =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl <;> simp [credit,lazyHead] at t ⊢ <;> omega
  | lookup p =>
    have := find_le p
    simp [credit,lazyHead,leaves];omega
  | lookupF p =>
    have := find_le p
    simp [credit,lazyHead,leaves];omega
  | filter _ s _ =>
    have := sublist_le s.sublist
    simp [credit,lazyHead,leaves]; omega
  | keys => rw [key_leaves]; omega
  | @merge xs f ys g =>
    have := merge_le (depth (fields ys)) xs ys f g
    simp [credit,lazyHead,leaves];omega
  | _ => simp only [leaves,credit,boolLit] at * <;> omega

theorem leaves_le_events {σ ds e v w} (r : Execution σ ds e v w) : leaves v ≤ w := by
  induction r with
  | done t => simpa only [credit,Nat.add_zero] using events t
  | more _ _ ih => exact Nat.le_trans ih (Nat.le_add_left ..)

namespace Witness
theorem tree_leaves (n) : leaves (tree n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change leaves (tree n) + (leaves (tree n) + 0) = _
    rw [ih,Nat.pow_succ,Nat.mul_two,Nat.add_zero]

theorem exact_leaves (k n) : leaves (result k n) = tower (k+1) n :=
  tree_leaves (tower k n)

theorem work_floor {k xs w}
    (r : Execution (initial (arr xs)) [] (term k) (result k xs.length) w) :
    tower (k+1) xs.length ≤ w := by
  rw [← exact_leaves]
  exact leaves_le_events r
end Witness
#print axioms leaves_le_events
#print axioms Witness.work_floor
end Hierarchy
