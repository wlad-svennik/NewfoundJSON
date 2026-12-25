import Clone
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}

theorem seqAppend {α} {R : α → Nat → Prop} {xs ys n}
    (h : Seq (fun _ => R) 0 (xs++ys) n) :
    ∃ a b, n = a+b ∧ Seq (fun _ => R) 0 xs a ∧ Seq (fun _ => R) 0 ys b := by
  induction xs generalizing n with
  | nil => exact ⟨0,n,by simp,.nil,h⟩
  | cons x xs ih =>
    cases h with
    | cons g r =>
      obtain ⟨a,b,rfl,l,s⟩ := ih (r.shift 0)
      exact ⟨_,_,(Nat.add_assoc _ _ _).symm,.cons g (l.shift 1),s⟩

theorem interleave {α} {R S U : α → Nat → Prop} {p q : α → Bool}
    {xs : List α} {n m}
    (h : Seq (fun _ => R) 0 (xs.filter p) n)
    (g : Seq (fun _ => S) 0 (xs.filter q) m)
    (f : ∀ x ∈ xs, (p x = true → ∀ i, R x i → U x i) ∧
       (q x = true → ∀ i, S x i → U x i)) :
    ∃ k, k ≤ n+m ∧ Seq (fun _ => U) 0 (xs.filter fun x => p x || q x) k := by
  induction xs generalizing n m with
  | nil => cases h; cases g; exact ⟨0,by omega,.nil⟩
  | cons x xs ih =>
    have a := f x (.head _)
    have tail := fun z hz => f z (.tail _ hz)
    cases ep : p x <;> cases eq : q x <;>
      simp only [List.filter_cons,ep,eq,Bool.false_eq_true,↓reduceIte,Bool.or_false,Bool.or_true] at *
    · exact ih h g tail
    · cases g with
      | cons v s =>
        obtain ⟨k,l,b⟩ := ih h (s.shift 0) tail
        refine ⟨_,?_,.cons (a.2 True.intro _ v) (b.shift 1)⟩; omega
    · cases h with
      | cons v s =>
        obtain ⟨k,l,b⟩ := ih (s.shift 0) g tail
        refine ⟨_,?_,.cons (a.1 True.intro _ v) (b.shift 1)⟩; omega
    · cases h with
      | cons v s =>
        cases g with
        | cons _ z =>
          obtain ⟨k,l,b⟩ := ih (s.shift 0) (z.shift 0) tail
          refine ⟨_,?_,.cons (a.1 True.intro _ v) (b.shift 1)⟩; omega

def assigned (σ : Dict) (ρ : Local) : Local := fun x => (σ x).getD (ρ x)
def selected (xs : List String) (u : Uses) := u.filter fun z => xs.contains z.1

theorem distribute {u : Uses} {z : String} (ck : Depth.copiesOK c)
    (v : Val L c t x m)
    (ok : Depth.UseOK c f t ((selected [z] u).map Prod.snd))
    (ρ : Local) (eq : ρ z = x) :
    ∃ k, k ≤ m ∧ Slots L (Val L c) ρ (c.kid f) (selected [z] u) k := by
  generalize he : selected [z] u = us at *
  have same : ∀ a ∈ us, ρ a.1 = x := by
    rw [← he]
    simp [selected]; rintro a b _ rfl; exact eq
  by_cases d : 1 < us.length
  · have h : ∀ a ∈ us, ∃ k, (c.n+1)*k ≤ m ∧ Wrap L (Val L c) (c.kid f a.2) (ρ a.1) k := by
      intro a ha
      have h := ok.2 a.2 (List.mem_map_of_mem ha)
      rw [if_pos (by simpa using d)] at h
      obtain ⟨_,le,g⟩ := v.copy ck h.1
      rw [same a ha]
      exact ⟨_,le,.inl ⟨_,h.2,g⟩⟩
    have aux : ∀ ys : Uses, ys ⊆ us →
        ∃ k, (c.n+1)*k ≤ ys.length*m ∧ Slots L (Val L c) ρ (c.kid f) ys k := by
      intro ys
      induction ys with
      | nil => exact fun _ => ⟨0,by simp,.nil⟩
      | cons a ys ih =>
        intro sub
        obtain ⟨_,l,g⟩ := h _ (sub (.head _))
        obtain ⟨_,b,s⟩ := ih fun _ hz => sub (.tail _ hz)
        refine ⟨_,?_,.cons g (s.shift 1)⟩
        rw [List.length_cons,Nat.succ_mul ys.length,Nat.mul_add]; omega
    obtain ⟨k,b,s⟩ := aux us (fun _ h => h)
    have l := ok.1
    rw [List.length_map] at l
    exact ⟨_,Nat.le_of_mul_le_mul_left (Nat.le_trans b (Nat.mul_le_mul_right _ (by omega))) (by omega),s⟩
  · cases us with
    | nil => exact ⟨0,by omega,.nil⟩
    | cons z zs =>
      have : zs = [] := List.length_eq_zero_iff.mp (by simpa using d)
      subst zs
      have p : t ∈ c.kid f z.2 := by simpa using ok.2
      refine ⟨m,by omega,Seq.cons ?_ .nil⟩
      rw [same z (.head _)]
      exact .inl ⟨_,p,v⟩

def Budget (L : Layout) (c : C) (f : T) (u : Uses) (p : P) (bs : Bindings) (m : Nat) :=
  ∀ ρ : Local, (∀ z ∈ names p, ∀ v, dict bs z = some v → ρ z = v) →
    ∃ k, k ≤ m ∧ Slots L (Val L c) ρ (c.kid f) (selected (names p) u) k

theorem separated {α} {l r : List α} {x : α} (n : (l++r).Nodup) (a : x ∈ l) (b : x ∈ r) : False := by
  induction l with
  | nil => cases a
  | cons z l ih =>
    rw [List.cons_append,List.nodup_cons] at n
    rcases List.mem_cons.mp a with rfl|h
    · exact n.1 (List.mem_append_right _ b)
    · exact ih n.2 h
theorem cont (l r : List String) (x : String) : (l++r).contains x = (l.contains x || r.contains x) := by
  apply Bool.eq_iff_iff.mpr; simp
theorem budgetJoin {p q : P} {u : Uses} {xs ys : Bindings}
    (nd : (names p ++ names q).Nodup)
    (ha : Budget L c f u p xs m) (hb : Budget L c f u q ys n)
    (ns : xs.map Prod.fst = names p) :
    Budget L c f u (.cons p q) (xs++ys) (m+n) := by
  intro ρ eq
  rw [names] at eq
  obtain ⟨a,la,sa⟩ := ha ρ fun z hz v hv =>
    eq z (List.mem_append_left _ hz) v (by rw [dict_append,hv]; rfl)
  obtain ⟨b,lb,sb⟩ := hb ρ fun z hz v hv => by
    have no : z ∉ xs.map Prod.fst := by
      rw [ns]; exact fun h => separated nd h hz
    have h : dict xs z = none := by
      clear ns ha eq
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        simp only [List.map_cons,List.mem_cons,not_or] at no
        simp only [dict,if_neg no.1]; exact ih no.2
    exact eq z (List.mem_append_right _ hz) v (by rw [dict_append,h];exact hv)
  obtain ⟨k,l,s⟩ := interleave (U:=fun z => Wrap L (Val L c) (c.kid f z.2) (ρ z.1))
    sa sb (fun _ _ => ⟨fun _ _ => id,fun _ _ => id⟩)
  exact ⟨k,by omega,by simpa [selected,names,cont] using s⟩

end Carry
