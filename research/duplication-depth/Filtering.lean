import Mapping
namespace Depth

/-- If item i survives, there can be j ≤ i survivors before it and
    r < a.w-i survivors after it. This covers exactly the possible
    (width,position) pairs, including the two endpoints. -/
abbrev Positions (c : C) (f a : T) :=
  ∀ i ∈ List.range a.w, ∀ j ∈ List.range (i+1), ∀ r ∈ List.range (a.w-i),
    c.allowed (f.array (j+1+r)) j = true ∧
    C.sub (c.kid (a.up 0) i) (c.kid (f.array (j+1+r)) j)

abbrev FilterOK (c : C) (f a : T) :=
  a.w ≤ c.keys.length ∧ (0 < a.w → cp c a 0) ∧
  (∀ w ∈ List.range (a.w+1), f.array w ∈ c.ret f a) ∧
  Links c f (a.up 0) (f.mask a.w) ∧ Positions c f a

/-- The erased semantics may choose any mask. i and j count the items
    consumed and kept respectively. Each retained item moves once. -/
inductive Retain : Nat → Nat → E → E → Prop where
  | nil : Retain i j .nil .nil
  | drop : Retain (i+1) j xs ys → Retain i j (.pair i x xs) ys
  | keep : Retain (i+1) (j+1) xs ys → Retain i j (.pair i x xs) (.pair j x ys)

variable {c : C} {f a g : T} {xs ys ts v : E}

theorem Retain.size {i j} (r : Retain i j xs ys) :
    ys.keys.length ≤ xs.keys.length ∧ ys.keys = List.range' j ys.keys.length ∧
    μ c ys ≤ μ c xs := by
  induction r with
  | nil => exact ⟨Nat.le_refl _,rfl,Nat.le_refl _⟩
  | drop _ ih =>
    simp only [E.keys, List.length_cons, μ]
    exact ⟨by omega,ih.2.1,by omega⟩
  | keep _ ih =>
    simp only [E.keys,List.length_cons,List.range'_succ,μ]
    exact ⟨by omega,congrArg _ ih.2.1,by omega⟩

theorem Retain.row {i j w} (r : Retain i j xs ys) (pos : Positions c f a)
    (s : Row c xs (a.up 0)) (le : j ≤ i) (len : i+xs.keys.length = a.w)
    (width : j+ys.keys.length = w) : Row c ys (f.array w) := by
  induction r with
  | nil => rfl
  | drop _ ih =>
    simp only [E.keys,List.length_cons] at len
    exact ih (pair_ok.mp s).2 (by omega) (by omega) width
  | @keep i j xs ys x r ih =>
    simp only [E.keys,List.length_cons] at len width
    have b := (r.size (c:=c)).1
    obtain ⟨key,sub⟩ := pos i (List.mem_range.mpr (by omega)) j
      (List.mem_range.mpr (by omega)) ys.keys.length (List.mem_range.mpr (by omega))
    rw [show j+1+ys.keys.length = w by omega] at key sub
    obtain ⟨⟨_,h⟩,t⟩ := pair_ok.mp s
    exact pair_ok.mpr ⟨⟨key,widen h sub⟩,ih t (by omega) (by omega) (by omega)⟩

/-- The same reduced weight pays independently for the test argument
    and the possible survivor. An empty input needs no copy. -/
theorem splitRows (ck : copiesOK c) (ok : FilterOK c f a) (dv : xs.data = true)
    (s : Row c xs a) (ks : xs.keys = List.range a.w) (nw : a.w ≤ c.n) :
    Row c (xs.copy 0) (a.up 0) ∧ 2 * μ c (xs.copy 0) ≤ μ c xs := by
  by_cases h : 0 < a.w
  · obtain ⟨r,b⟩ := deep (j:=0) ck dv s (dst:=.row (a.up 0)) ⟨ok.2.1 h,rfl⟩
    exact ⟨r,Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) b⟩
  · rw [show a.w = 0 by omega] at ks
    cases xs <;> simp_all [E.keys,E.copy,Row,Good,valid,μ]

theorem filter_sound (ck : copiesOK c) (ok : FilterOK c f a)
    (tests : Walk (a.up 0) g v (xs.copy 0) ts) (keep : Retain 0 0 (xs.copy 0) ys)
    (dv : v.data = true) (gv : Has c v [g]) (gg : g ∈ c.kid f 0)
    (ha : a.k = .arr) (af : fits c a xs) (ff : f.h.length ≤ c.d)
    (sx : Row c xs a) (dx : xs.data = true) :
    let z := E.screen (f.mask a.w) ts (.node (f.array ys.keys.length) 0 ys)
    Has c z (c.ret f a) ∧
    μ c z ≤ W c f.h.length + μ c v + W c a.h.length + μ c xs := by
  obtain ⟨nw,ks⟩ := af.2 ha
  obtain ⟨r,b⟩ := splitRows ck ok dx sx ks nw
  have eq : (xs.copy 0).keys = List.range a.w := (copy_keys _ _).trans ks
  obtain ⟨gt,mt⟩ := tests.sound ck ok.2.2.2.1 dv gv gg r (by rw [eq];exact fun _ h => h)
  obtain ⟨len,ky,my⟩ := keep.size (c:=c)
  rw [eq,List.length_range] at len mt
  have row := keep.row ok.2.2.2.2 r (Nat.le_refl _) (by simp [eq]) (Nat.zero_add _)
  have fit : fits c (f.array ys.keys.length) ys :=
    ⟨ff,fun _ => ⟨Nat.le_trans len nw,ky.trans List.range_eq_range'.symm⟩⟩
  have lo : 0 < scale c (a.up 0) := by unfold scale;split <;> omega
  have hi : a.w ≤ scale c (a.up 0) := by
    change a.w ≤ scale c a
    unfold scale;split <;> omega
  have m : μ c ts ≤ μ c (xs.copy 0) + a.w + μ c v := by
    apply Nat.le_of_mul_le_mul_left _ lo
    rw [Nat.mul_add]
    exact Nat.le_trans mt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
  have := Wpos c a.h.length
  dsimp only
  constructor
  · change ((decide (f.h.length ≤ c.d) && _) && _) = true
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ff,gt⟩,
      node_ok.mpr ⟨⟨ok.2.2.1 _ (List.mem_range.mpr (by omega)),fit⟩,row⟩⟩
  · simp [μ,T.pad,T.array];omega

#print axioms filter_sound
end Depth
