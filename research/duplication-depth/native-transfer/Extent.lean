import Tables
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
def pins : P → Nat
  | .cons p q => 1+pins p+pins q
  | _ => 1
theorem patPins {p q} (h : Patt p q) : pins p ≤ q.size := by
  induction h using Patt.rec (motive_2 := fun p _ _ q _ => pins p ≤ q.size) <;>
    simp only [pins,Pattern.size] <;> omega

/-- Unfold shared subtrees, counting every expression and pattern
    constructor, including cached references and suspended code. -/
def nodes : E → Nat
  | .cell _ x y | .ap x y => 1+nodes x+nodes y
  | .lam p b => 1+pins p+nodes b
  | .ref _ v | .obj v => 1+nodes v
  | _ => 1
def bonus : Fallback → Nat
  | none => 0
  | some (p,b) => 1+nodes (.lam p b)
def extra : Mode → Nat
  | .fields fb => bonus fb
  | _ => 0
def load (ρ : Local) (u : Uses) := (u.map fun z => nodes (ρ z.1) - 1).sum
@[simp] theorem load_append (ρ l r) : load ρ (l++r) = load ρ l + load ρ r := by
  simp [load,Duplication.sum_append]
theorem under (ρ q u) :
    load (shadow (Pattern.names q) ρ) u = load ρ (Depth.minusNames u q) := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    unfold load Depth.minusNames at *
    by_cases h : z.1 ∈ q.names
    · simpa [List.filter_cons,h,shadow,nodes] using ih
    · simp [List.filter_cons,h,shadow] at ih ⊢;exact ih
theorem Shape.extent {ρ mode u} (s : Shape L ρ mode u x) :
    nodes x + extra mode ≤ 6*u.size + load ρ u.uses := by
  induction s with
  | var => simp [Expr.size,extra,Expr.uses,load];omega
  | atom | prim | nil | empty => simp [nodes,extra,bonus,Expr.size];omega
  | @lam p q i b ρ r hp _ _ _ ih =>
    rw [patNames hp,under] at ih
    have := patPins hp
    simp only [Expr.uses,Expr.size,extra,nodes] at *;omega
  | @obj ρ fb =>
    cases fb <;> simp only [table,nodes,extra,bonus,Expr.size,Expr.uses] at * <;> omega
  | _ =>
    simp only [nodes,extra,bonus,Expr.size,Expr.uses,load_append,binary,arr,List.foldr] at * <;> omega

def unitCost (L : Layout) := 6*L.cap+12

theorem load_bound {ρ slots u} (s : Slots L (Val L c) ρ slots u m)
    (h : ∀ {a v n}, n ≤ m → Val L c a v n → nodes v+2 ≤ unitCost L*n) :
    load ρ u ≤ unitCost L*m := by
  induction u generalizing m with
  | nil => cases s;exact Nat.zero_le _
  | cons z u ih =>
    cases s with
    | @cons _ _ b _ d g r =>
      have t := ih (r.shift 0) (fun l => h (by omega))
      have k : nodes (ρ z.1)-1 ≤ unitCost L*b := by
        rcases g with ⟨_,_,v⟩|⟨_,_,he,_,_,_,v⟩
        · have := h (by omega) v;omega
        · rw [he,nodes];have := h (by omega) v;omega
      rw [Nat.mul_add]; exact Nat.add_le_add k t

theorem seq_bound {i xs} (s : Rows (Val L c) c t i xs m)
    (h : ∀ {a v n}, n ≤ m → Val L c a v n → nodes v+2 ≤ unitCost L*n) :
    nodes (arr xs) ≤ unitCost L*m+1 := by
  induction s with
  | nil => exact Nat.le_add_left _ _
  | cons g _ ih =>
    obtain ⟨_,_,_,v⟩ := g
    have l := h (by omega) v
    have r := ih (fun l => h (by omega))
    change nodes (.cell none _ (arr _)) ≤ _;rw [nodes,Nat.mul_add];omega

theorem dict_bound {i xs} (s : Dicts (Val L c) L c t i xs m)
    (h : ∀ {a v n}, n ≤ m → Val L c a v n → nodes v+2 ≤ unitCost L*n) :
    nodes (fields xs) ≤ unitCost L*m+1 := by
  induction s with
  | nil => exact Nat.le_add_left _ _
  | cons g _ ih =>
    obtain ⟨_,_,_,v⟩ := g
    have l := h (by omega) v
    have r := ih (fun l => h (by omega))
    change nodes (.cell (some _) _ (fields _)) ≤ _;rw [nodes,Nat.mul_add];omega
end Carry
