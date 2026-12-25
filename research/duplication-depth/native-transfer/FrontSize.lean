import DepthSize
namespace Depth.Fast

/-- Count constructors independently of the *value* of any bit annotation. -/
def span : Expr → Nat
  | .lam _ p b => 1+p.size+span b
  | .app _ a b | .arith _ a b | .cell _ a b => 1+span a+span b
  | .array _ _ xs | .obj _ xs => 1+span xs
  | _ => 1

def cells : E → Nat
  | .hole _ | .nil => 1
  | .pair _ x y | .app _ _ _ x y | .arith _ _ _ x y | .invoke _ _ x y | .screen _ x y =>
    1 + cells x + cells y
  | .node _ _ fs => 1 + cells fs

theorem label_cells (x : E) (h) : cells (x.label h) = cells x := by
  induction x <;> simp [cells,E.label, *]

theorem uses_span (e : Expr) : e.uses.length ≤ span e := by
  induction e <;> simp only [Expr.uses,span,List.length_append,List.length_cons,List.length_nil] <;> try omega
  case lam i p b ih =>
    have : (minusNames b.uses p).length ≤ b.uses.length := List.length_filter_le _ _
    omega

theorem captures_cells (u : Uses) : cells (captures u) = 1+2*u.length := by
  induction u <;> simp only [captures,cells,List.length_nil,List.length_cons] <;> omega

def codeMass (b : Code) := cells b.body + b.pat.raw
def book (xs : List (Nat × Code)) := (xs.map (fun z => codeMass z.2)).sum
theorem book_append (xs ys) : book (xs ++ ys) = book xs + book ys := by
  simp [book,Duplication.sum_append]
def total (e : Expr) := cells e.skeleton + book e.functions
theorem total_bound (e : Expr) : total e ≤ 4*(span e * span e) := by
  induction e with
  | lam i p b ih =>
    have u := uses_span b
    have v : (minusNames b.uses p).length ≤ b.uses.length := List.length_filter_le _ _
    have z := Nat.le_trans (bind_size p b.uses)
      (Nat.mul_le_mul_left p.size (show 1+b.uses.length ≤ 1+span b by omega))
    have cons : ∀ (k : Nat) (c : Code) l, book ((k,c)::l) =
        cells c.body + c.pat.raw + book l := by intros; simp [book,codeMass]
    simp only [total,Expr.skeleton,cells,Expr.functions,captures_cells,cons,
      span,Nat.add_mul, Nat.mul_add, Nat.one_mul,Nat.mul_one] at ih z ⊢
    omega
  | app _ _ _ ia ib | arith _ _ _ ia ib | cell _ _ _ ia ib =>
    simp only [total,Expr.skeleton,cells,Expr.functions,book_append,span,
      Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at ia ib ⊢
    omega
  | array _ _ _ ih | obj _ _ ih =>
    simp only [total,Expr.skeleton,cells,Expr.functions,span,
      Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at ih ⊢
    omega
  | _ => simp [total,book,Expr.skeleton,cells,Expr.functions,span,
          Nat.add_mul,Nat.mul_add] <;> omega

theorem entry (xs : List (Nat × Code)) i :
    codeMass ((xs.lookup i).getD ⟨.endp,.nil,0⟩) ≤ book xs + 2 := by
  cases h : xs.lookup i with
  | none => exact Nat.le_add_left _ _
  | some v =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
    rw [eq,book_append]
    simp only [book,List.map_cons,List.sum_cons,Option.getD_some];omega

theorem get_bound (e : Expr) i : codeMass (e.lower.program i) ≤ 4*(span e * span e)+2 := by
  have t := total_bound e;unfold total at t
  exact Nat.le_trans (entry e.functions i) (by omega)

def count (ev : Evidence) :=
  1 + ev.keys.length + ev.res.length + ev.kids.length + ev.answers.length +
  ev.copies.length + ev.merges.length + ev.free.length + ev.root.length +
  (pool ev).length + (ev.answers.flatMap Prod.snd).length +
  (ev.free.flatMap Prod.snd).length

structure Bound (ev : Evidence) (n : Nat) : Prop where
  poolLen : (pool ev).length+1 ≤ n
  keys : ev.table.keys.length ≤ n
  copies : ev.table.copies.length ≤ n
  merges : ev.table.merges.length ≤ n
  calls : ev.table.calls.length ≤ n
  root : ev.root.length ≤ n
  res : ∀ i h, (ev.table.res i h).length ≤ n
  kid : ∀ t i, (ev.table.kid t i).length ≤ n
  ret : ∀ f a, (ev.table.ret f a).length ≤ n

theorem look_len {α : Type} [BEq α] [LawfulBEq α] (xs : List (α × Port)) (k : α) :
    ((xs.lookup k).getD []).length ≤ (xs.flatMap Prod.snd).length := by
  cases h : xs.lookup k with
  | none => exact Nat.zero_le _
  | some v =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp h
    rw [eq];simp only [List.flatMap_append,List.flatMap_cons,List.length_append,Option.getD_some];omega

theorem bounded {ev n} (h : count ev ≤ n) : Bound ev n := by
  simp only [count,pool,List.length_append] at h
  constructor
  · rw [pool,List.length_append];omega
  · exact show ev.keys.length ≤ n by omega
  · exact show ev.copies.length ≤ n by omega
  · exact show ev.merges.length ≤ n by omega
  · simp only [Evidence.table,List.length_map];omega
  · omega
  · intro i g;exact Nat.le_trans (look_len ev.res _) (by omega)
  · intro t i;simp only [Evidence.table];split
    · exact Nat.le_trans (look_len ev.res _) (by omega)
    · exact Nat.le_trans (look_len ev.kids _) (by omega)
  · intro f a;exact Nat.le_trans (look_len ev.answers _) (by omega)

theorem Bound.pos {ev n} (h : Bound ev n) : 1 ≤ n := Nat.le_trans (Nat.le_add_left _ _) h.poolLen
end Depth.Fast
