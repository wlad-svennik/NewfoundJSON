import Symbolic

namespace Wire.Cost
open Bridge Native

/-- Nodes in the native named syntax. A list of n entries has n cells and
    one terminator in addition to the entries. References include their value. -/
def nodes : E → Nat
  | .ref _ t | .obj t | .lam _ t => 1 + nodes t
  | .cell _ x y | .ap x y => 1 + nodes x + nodes y
  | _ => 1

/-- Even an opaque byte cap bounds the number of visits. The invariant
    includes the cheaper representation of a list tail inside its parent. -/
theorem cap_nodes {e} (p : pureJSON e = true) (t c : Bool) :
    nodes e ≤ 2 * measure e t c + (if t then 3 else 1) := by
  induction e generalizing t c <;> try cases p
  case lit => simp only [nodes]; split <;> omega
  case nil => simp only [nodes]; split <;> omega
  case obj x ih =>
    specialize ih p true false
    simp only [nodes,measure,if_true] at ih ⊢
    split <;> omega
  case cell k x xs ih it =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp p
    have h := ih a false false
    have g := it b true (!t || c)
    rw [nodes]
    simp only [@measure.eq_def (.cell _ _ _) _ _, opening, lastCost]
    split
    all_goals simp_all only [Bool.false_eq_true,if_false,if_true]
    all_goals split <;> simp_all [nodes,lastCost] <;> omega

def volume : S → B
  | .cap b => .plus (.times (.num 2) b) (.num 1)
  | .atom .. | .key _ | .nil => .num 1
  | .obj f => .plus (.num 1) (volume f)
  | .cell _ x y => .plus (.plus (.num 1) (volume x)) (volume y)
  | .many n s => .plus (.num 1) (.times n (.plus (.num 1) (volume s)))

theorem arr_nodes {s xs} (h : ∀ x ∈ xs, Fits s x)
    (ih : ∀ {v}, Fits s v → nodes v ≤ (volume s).val) :
    nodes (arr xs) ≤ 1 + xs.length * (1 + (volume s).val) := by
  induction xs with
  | nil => simp [arr,nodes]
  | cons x xs it =>
    change nodes (.cell none x (arr xs)) ≤ _
    rw [nodes,List.length_cons,Nat.succ_mul]
    have a := ih (h x (.head _))
    have b := it (fun _ m => h _ (.tail _ m))
    omega

theorem volume_ok {s v} (h : Fits s v) : nodes v ≤ (volume s).val := by
  induction s generalizing v <;> rw [Fits] at h
  case cap b =>
    have l := cap_nodes h.1 false false
    exact Nat.le_trans l (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h.2) 1)
  case atom => obtain ⟨_,_,rfl⟩ := h.1; exact Nat.le_refl _
  case key | nil => subst v; exact Nat.le_refl _
  case obj ih =>
    obtain ⟨_,rfl,p⟩ := h
    exact Nat.add_le_add_left (ih p) 1
  case cell i j =>
    obtain ⟨_,_,rfl,p,q⟩ := h
    exact Nat.add_le_add (Nat.add_le_add_left (i p) 1) (j q)
  case many ih =>
    obtain ⟨xs,rfl,le,els⟩ := h
    exact Nat.le_trans (arr_nodes els (fun h => ih h))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) 1)

/-- Bound the linked syntax visited by substitution, including both arms
    of If, even if evaluation later skips one. Never assign zero to a hole. -/
def footprint : A → Option B
  | .hole => none
  | .data s => some (volume s)
  | .prim _ | .var _ => some (.num 1)
  | .ref a | .lam _ a | .obj a => do return .plus (.num 1) (← footprint a)
  | .cell _ a b | .ap a b => do return .plus (.plus (.num 1) (← footprint a)) (← footprint b)
  | .map a b | .filter a b => do return .plus (.plus (.num 3) (← footprint a)) (← footprint b)
  | .logic _ a b => do return .plus (.plus (.num 5) (← footprint a)) (← footprint b)
  | .branch c a b => do
    return .plus (.plus (.plus (.num 6) (← footprint c)) (← footprint a)) (← footprint b)

theorem footprint_ok {a e b} (h : Rep a e) (ok : footprint a = some b) :
    nodes e ≤ b.val := by
  induction h generalizing b <;>
    simp only [footprint,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq,reduceCtorEq] at ok
  case data h => subst b; exact volume_ok h
  case var | prim => subst b; exact Nat.le_refl _
  case ref i | lam i | obj i =>
    obtain ⟨_,ok,rfl⟩ := ok
    exact Nat.add_le_add_left (i ok) 1
  case cell i j | ap i j | map i j | filter i j | logic i j =>
    obtain ⟨_,p,_,q,rfl⟩ := ok
    have a := i p
    have b := j q
    simp only [nodes,B.val,arr,List.foldr_cons,List.foldr_nil]; omega
  case branch i j k =>
    obtain ⟨_,p,_,q,_,r,rfl⟩ := ok
    have a := i p
    have b := j q
    have c := k r
    simp only [nodes,B.val,arr,List.foldr_cons,List.foldr_nil]; omega

/-- Top-level fields scanned by the native last-key-wins lookup. -/
def slots : E → Nat
  | .cell _ _ xs => 1 + slots xs
  | _ => 0

def slotBound : S → B
  | .cell _ _ xs => .plus (.num 1) (slotBound xs)
  | .cap b => .plus (.times (.num 2) b) (.num 1)
  | .many n _ => n
  | _ => .num 0

theorem slot_le (e) : slots e ≤ nodes e := by
  induction e <;> simp [slots,nodes] <;> omega

theorem slot_ok {s x} (h : Fits s x) : slots x ≤ (slotBound s).val := by
  induction s generalizing x
  case cap => exact Nat.le_trans (slot_le _) (volume_ok h)
  all_goals rw [Fits] at h
  case atom => obtain ⟨_,_,rfl⟩ := h.1; exact Nat.le_refl _
  case key | nil => subst x; exact Nat.le_refl _
  case obj => obtain ⟨_,rfl,_⟩ := h; exact Nat.le_refl _
  case cell _ i =>
    obtain ⟨_,_,rfl,_,q⟩ := h
    exact Nat.add_le_add_left (i q) 1
  case many =>
    obtain ⟨xs,rfl,le,rest⟩ := h
    have len : slots (arr xs) = xs.length := by
      clear le rest
      induction xs with
      | nil => rfl
      | cons x xs ih => change 1 + slots (arr xs) = xs.length + 1; omega
    rw [len]; exact le
end Wire.Cost
