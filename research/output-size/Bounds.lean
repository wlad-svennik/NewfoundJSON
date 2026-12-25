import Wire

namespace Wire
open Bridge Native

/-- A monotone formula with the concrete schema limits carried by its leaves. -/
inductive B where
  | num (n : Nat)
  | param (name : String) (limit : Nat)
  | plus (a b : B)
  | times (a b : B)
  | peak (a b : B)
  deriving Repr

def B.val : B → Nat
  | .num n | .param _ n => n
  | .plus a b => a.val + b.val
  | .times a b => a.val * b.val
  | .peak a b => max a.val b.val

/-- A byte cap can hide any data subtree. A known string can also serve as
    a projection key. Named cells are fields, unnamed cells are array entries. -/
inductive S where
  | cap (b : B)
  | atom (integer : Bool) (b : B)
  | key (k : String)
  | nil
  | obj (fields : S)
  | cell (k : Option String) (x xs : S)
  | many (n : B) (elem : S)
  deriving Repr

def Fits : S → E → Prop
  | .cap b, v => pureJSON v = true ∧ measure v ≤ b.val
  | .atom i b, v => (∃ k x, v = .lit k x) ∧ (i = true → Num.isInt v = true) ∧ measure v ≤ b.val
  | .key k, v => v = .lit "str" k
  | .nil, v => v = .nil
  | .obj s, v => ∃ x, v = .obj x ∧ Fits s x
  | .cell k s t, v => ∃ x y, v = .cell k x y ∧ Fits s x ∧ Fits t y
  | .many n s, v => ∃ xs, v = arr xs ∧ xs.length ≤ n.val ∧ ∀ x ∈ xs, Fits s x

def width (s : S) (tail close : Bool := false) : B :=
  match s with
  | .cap b | .atom _ b => b
  | .key k => .num (quote k).utf8ByteSize
  | .nil => .num (if tail then 0 else 2)
  | .obj f => .plus (.num 2) (width f true false)
  | .cell k x xs => .plus (.plus (.num (opening tail + keyCost k)) (width x false false))
      (match xs with
       | .nil => .num (lastCost tail close)
       | _ => .plus (.num 2) (width xs true (!tail || close)))
  | .many n s => .peak (.num 2) (.times n (.plus (.num 2) (width s false false)))

theorem pure_arr {xs : List E} (h : ∀ x ∈ xs, pureJSON x = true) :
    pureJSON (arr xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change pureJSON (.cell none x (arr xs)) = true
    simp only [pureJSON,h x (.head _),ih (fun _ m => h _ (.tail _ m)),Bool.and_self]

theorem Fits.pure {s v} (h : Fits s v) : pureJSON v = true := by
  induction s generalizing v <;> rw [Fits] at h
  case cap => exact h.1
  case atom => obtain ⟨_,_,rfl⟩ := h.1; rfl
  case key | nil => subst v; rfl
  case obj ih => obtain ⟨_,rfl,hh⟩ := h; rw [pureJSON]; exact ih hh
  case cell ix it =>
    obtain ⟨_,_,rfl,hx,ht⟩ := h
    simp only [pureJSON,ix hx,it ht,Bool.and_self]
  case many ih =>
    obtain ⟨xs,rfl,_,hh⟩ := h
    exact pure_arr (fun _ m => ih (hh _ m))

theorem arr_bound (x : E) (xs : List E) (w : Nat)
    (h : ∀ a ∈ x::xs, measure a ≤ w) :
    measure (arr (x::xs)) ≤ (x::xs).length * (2+w) := by
  induction xs generalizing x with
  | nil =>
    have hx := h x (.head _)
    change measure (.cell none x .nil) ≤ 1 * (2+w)
    simp [measure,opening,keyCost,lastCost]; omega
  | cons y ys ih =>
    have hx := h x (.head _)
    have ht := ih y (fun _ m => h _ (.tail _ m))
    change measure (.cell none y (arr ys)) ≤ _ at ht
    change measure (.cell none x (.cell none y (arr ys))) ≤ _
    rw [List.length_cons,Nat.succ_mul]
    simp only [measure,opening,keyCost,Bool.false_eq_true,if_false,if_true,
      Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or] at ht ⊢
    split <;> simp_all [lastCost] <;> omega

theorem bounds {s v} (h : Fits s v) (t c : Bool) :
    measure v t c ≤ (width s t c).val := by
  induction s generalizing v t c <;> rw [Fits] at h
  case cap => exact Nat.le_trans (cheaper _ _ _) h.2
  case atom => exact Nat.le_trans (cheaper _ _ _) h.2.2
  case key | nil => subst v; exact Nat.le_refl _
  case obj ih =>
    obtain ⟨x,rfl,hx⟩ := h
    exact Nat.add_le_add_left (ih hx true false) 2
  case cell k a b ix it =>
    obtain ⟨x,y,rfl,hx,hy⟩ := h
    rw [@measure.eq_def _ _ _, @width.eq_def _ _ _]; simp only [B.val]
    apply Nat.add_le_add (Nat.add_le_add_left (ix hx false false) _)
    cases b
    case nil => rw [Fits] at hy; subst y; exact Nat.le_refl _
    all_goals
      have ht := it hy true (!t || c)
      simp only [B.val]
      split
      · unfold lastCost; split <;> omega
      · exact Nat.add_le_add_left ht 2
  case many n a ih =>
    obtain ⟨xs,rfl,hn,hx⟩ := h
    apply Nat.le_trans (cheaper _ _ _)
    rw [width,B.val]
    cases xs with
    | nil => exact Nat.le_trans (Nat.le_refl 2) (Nat.le_max_left _ _)
    | cons x xs =>
      exact Nat.le_trans (arr_bound x xs (width a).val (fun _ m => ih (hx _ m) false false))
        (Nat.le_trans (Nat.mul_le_mul_right _ hn) (Nat.le_max_right _ _))

theorem payload {s v} (h : Fits s v) :
    (render v false).utf8ByteSize ≤ (width s).val := by
  rw [measured h.pure, show "".utf8ByteSize = 0 from rfl, Nat.zero_add]
  exact bounds h false false
end Wire
