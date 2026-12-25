import Meter
namespace Depth.Fast

/-- One primitive query includes a table lookup or membership test.
    The second projection counts queries, including failed tests. -/
structure Test where
  ok : Bool
  ticks : Nat

def one (b : Bool) : Test := ⟨b,1⟩
def both (x y : Test) : Test := ⟨x.ok && y.ok,x.ticks+y.ticks+1⟩
infixr:35 " &&&? " => both

def each {α} (xs : List α) (f : α → Test) : Test :=
  xs.foldl (fun a x => both a (f x)) (one true)

@[simp] theorem both_ok (x y) : (both x y).ok = true ↔ x.ok = true ∧ y.ok = true := by
  simp [both]
@[simp] theorem one_ok (b) : (one b).ok = b := rfl
@[simp] theorem each_ok {α} (xs : List α) (f : α → Test) :
    (each xs f).ok = true ↔ ∀ x ∈ xs, (f x).ok = true := by
  have aux (ys : List α) (a : Test) :
      (ys.foldl (fun b x => both b (f x)) a).ok = true ↔ a.ok = true ∧ ∀ x ∈ ys, (f x).ok = true := by
    induction ys generalizing a with
    | nil => simp
    | cons y ys ih => simp [ih,and_assoc]
  simp [each,aux]

theorem each_le {α} {xs : List α} {f : α → Test} {n m}
    (l : xs.length ≤ n) (h : ∀ x ∈ xs, (f x).ticks ≤ m) :
    (each xs f).ticks ≤ 1+n*(m+1) := by
  have aux (ys : List α) (a : Test) (hs : ∀ x ∈ ys, (f x).ticks ≤ m) :
      (ys.foldl (fun b x => both b (f x)) a).ticks ≤ a.ticks+ys.length*(m+1) := by
    induction ys generalizing a with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
      exact Nat.le_trans (ih (both a (f y)) (fun x e => hs x (.tail _ e))) (by
        have := hs y (.head _);unfold both;dsimp;omega)
  exact Nat.le_trans (aux xs (one true) h) (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _)

theorem get_row {α β : Type} [BEq α] [LawfulBEq α] (xs : List (α × List β)) (k : α) :
    (xs.lookup k).getD [] = [] ∨ (k,(xs.lookup k).getD []) ∈ xs := by
  cases h : xs.lookup k with
  | none => exact .inl rfl
  | some v =>
    obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp h
    right;rw [e];simp

def pool (ev : Evidence) : Port := ev.res.flatMap Prod.snd ++ ev.kids.flatMap Prod.snd

theorem get_part {α : Type} [BEq α] [LawfulBEq α] (xs : List (α × Port)) (k : α) :
    (xs.lookup k).getD [] ⊆ xs.flatMap Prod.snd := by
  intro x hx
  rcases get_row xs k with eq|m
  · rw [eq] at hx;contradiction
  · exact List.mem_flatMap.mpr ⟨_,m,hx⟩

theorem child_part (ev : Evidence) (t i) : ev.table.kid t i ⊆ pool ev := by
  intro x h
  simp only [Evidence.table] at h
  apply List.mem_append.mpr
  split at h
  · exact .inl (get_part _ _ h)
  · exact .inr (get_part _ _ h)

theorem sub_length {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have hit : x ∈ ys := sub (.head _)
    have h := ih (ys:=ys.erase x) tail (fun {y} hy =>
      (List.mem_erase_of_ne (show y ≠ x by rintro rfl; exact absent hy)).mpr (sub (.tail _ hy)))
    rw [List.length_erase_of_mem hit] at h
    have := List.length_pos_of_mem hit
    simp only [List.length_cons];omega

/-- A width read from evidence must never drive an unchecked range. -/
def fit (c : C) (t : T) (xs : E) :=
  decide (t.h.length ≤ c.d ∧ (t.k = .arr → t.w ≤ c.n ∧
    t.w = xs.keys.length ∧ xs.keys = List.range xs.keys.length))

@[simp] theorem fit_ok (c t xs) : fit c t xs = true ↔ fits c t xs := by
  rw [fit,decide_eq_true_eq,fits]
  constructor
  · rintro ⟨a,b⟩;refine ⟨a,fun k => ?_⟩
    obtain ⟨l,e,v⟩ := b k;exact ⟨l,by rw [e]; exact v⟩
  · rintro ⟨a,b⟩;refine ⟨a,fun k => ?_⟩
    obtain ⟨l,v⟩ := b k;exact ⟨l,by rw [v,List.length_range],by rw [v,List.length_range]⟩

def sub (p q : Port) := each p (fun t => one (decide (t ∈ q)))
def link (c : C) (f a : T) (p : Port) :=
  one (decide ((f,a) ∈ c.calls)) &&&? sub (c.ret f a) p
@[simp] theorem sub_ok (p q) : (sub p q).ok = true ↔ C.sub p q := by simp [sub,C.sub]
@[simp] theorem link_ok (c f a p) : (link c f a p).ok = true ↔ c.link f a p := by simp [link,C.link]

def iterate (c : C) (f a : T) :=
  one (decide (f.array a.w ∈ c.ret f a)) &&&?
    each (c.kid f 0) fun g =>
      one (decide (a.w ≤ c.keys.length)) &&&?
      each (List.range (min a.w c.keys.length)) fun i =>
        one (decide ((1 < a.w → cp c g (-(i:Int)-1)) ∧ c.allowed (f.array a.w) i = true)) &&&?
        each (c.kid a i) fun t => link c (a.cb g i) t (c.kid (f.array a.w) i)

@[simp] theorem iterate_ok (c f a) : (iterate c f a).ok = true ↔ IterOK c f a := by
  simp only [iterate,both_ok,each_ok,one_ok,decide_eq_true_eq,link_ok,IterOK,Links,and_assoc]
  apply and_congr_right
  intro _
  constructor
  · intro h g m
    obtain ⟨l,r⟩ := h g m
    rwa [Nat.min_eq_left l] at r
  · intro h g m
    have z : List.range a.w ⊆ c.keys := by
      intro i e
      have w := (h g m i e).2.1
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp w).1
    have t := sub_length List.nodup_range z
    rw [List.length_range] at t
    exact ⟨t,by rw [Nat.min_eq_left t];exact h g m⟩

/-- Refuse an oversized width before constructing any ranges. -/
def screen (c : C) (f a : T) :=
  if a.w ≤ c.keys.length then
    one (decide (0 < a.w → cp c a 0)) &&&?
    (each (List.range (a.w+1)) fun w => one (decide (f.array w ∈ c.ret f a))) &&&?
    (each (c.kid f 0) fun g => each (List.range a.w) fun i =>
      one (decide ((1 < a.w → cp c g (-(i:Int)-1)) ∧ c.allowed (f.mask a.w) i = true)) &&&?
      each (c.kid (a.up 0) i) fun t => link c (a.cb g i) t (c.kid (f.mask a.w) i)) &&&?
    each (List.range a.w) fun i => each (List.range (i+1)) fun j =>
      each (List.range (a.w-i)) fun r =>
        let out := f.array (j+1+r)
        one (c.allowed out j) &&&? sub (c.kid (a.up 0) i) (c.kid out j)
  else one false

@[simp] theorem screen_ok (c f a) : (screen c f a).ok = true ↔ FilterOK c f a := by
  unfold screen FilterOK
  split
  · rename_i h
    simp only [h,true_and,both_ok,each_ok,one_ok,decide_eq_true_eq,link_ok,sub_ok,Links,
      Positions,and_assoc]
    rfl
  · simp [*]

/-- Charge the entire resolved pattern, including occurrence lists. -/
def saveFold (P : Program) (c : C) (f a : T) : Test :=
  ⟨decide (FoldStart P c f a),1 + (P a.site).pat.raw⟩

def turns (c : C) (f a g t : T) :=
  if t.k = .arr then
    if t.w ≤ c.keys.length then
      each (List.range t.w) fun i =>
        let p := t.args f i
        one (decide ((1 < t.w → cp c f (-(i:Int)-1) ∧ cp c g (-(i:Int)-1)) ∧
          c.allowed p 0 = true ∧ c.allowed p 1 = true)) &&&?
        sub (c.ret f a) (c.kid p 0) &&&? sub (c.kid t i) (c.kid p 1) &&&?
        link c (t.cb g i) p (c.ret f a)
    else one false
  else one true

def foldCheck (c : C) (f a : T) :=
  sub (c.kid a 0) (c.ret f a) &&&?
    each (c.kid f 0) fun g => one (decide (g.k = K.lam)) &&&?
      each (c.kid a 1) fun t => turns c f a g t

@[simp] theorem turns_ok (c f a g t) :
    (turns c f a g t).ok = true ↔
    (t.k = K.arr → t.w ≤ c.keys.length ∧ ∀ i ∈ List.range t.w, TurnOK c f a g t i) := by
  unfold turns
  split
  · split
    · simp only [*,TurnOK,and_assoc,each_ok,both_ok,one_ok,sub_ok,link_ok,decide_eq_true_eq,true_implies,true_and]
    · simp [*]
  · simp [*]

@[simp] theorem foldCheck_ok (c f a) :
    (foldCheck c f a).ok = true ↔ FoldOK c f a := by
  simp only [foldCheck,FoldOK,both_ok,sub_ok,each_ok,one_ok,decide_eq_true_eq,turns_ok]

end Depth.Fast
