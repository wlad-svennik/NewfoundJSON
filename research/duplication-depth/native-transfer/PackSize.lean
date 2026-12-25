import Generate
namespace Carry.Gen
open Depth
open Front (numberSpace tagSpace historySpace portSpace pairSpace evidenceSpace)
variable {m d n : Nat} {s : DB}

theorem unique_spec {α : Type} [DecidableEq α] (xs : List α) :
    (unique xs).length ≤ xs.length ∧ unique xs ⊆ xs := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,List.Subset.refl _⟩
  | cons a as ih =>
    rw [unique,List.length_cons]
    split
    · exact ⟨Nat.le.step ih.1,fun {_} h => .tail _ (ih.2 h)⟩
    · exact ⟨Nat.succ_le_succ ih.1,List.cons_subset_cons _ ih.2⟩

theorem ids_len {α} [DecidableEq α] (l : s.length ≤ n) (k) (f : Fact → α) :
    (ids s k f).length ≤ n :=
  Nat.le_trans (unique_spec _).1 (by rw [List.length_map];exact Nat.le_trans (List.length_filter_le _ _) l)

theorem from_ids {α} [DecidableEq α] {k} {f : Fact → α} {x}
    (h : x ∈ ids s k f) : ∃ a ∈ s, f a = x := by
  obtain ⟨r,a,e⟩ := List.mem_map.mp ((unique_spec _).2 h)
  exact ⟨_,(List.mem_filter.mp a).1,e⟩

theorem sum_le {α : Type} {xs : List α} {f : α → Nat} {b} (l : xs.length ≤ n)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ n*b := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      rw [List.map_cons,List.sum_cons,Nat.succ_mul,Nat.add_comm (n*b)]
      exact Nat.add_le_add (h a (.head _)) (ih (by simpa using l) (fun _ e => h _ (.tail _ e)))

theorem flat_le {α β : Type} {xs : List α} {f : α → List β}
    (l : xs.length ≤ n) (h : ∀ x, (f x).length ≤ n) :
    ((xs.map fun x => (x,f x)).flatMap Prod.snd).length ≤ n*n := by
  rw [List.length_flatMap,List.map_map];exact sum_le l (fun x _ => h x)

theorem field_len {α : Type} [DecidableEq α] {β : Type} (l : s.length ≤ n)
    (k) (g : Fact → α) (f : α → β) : ((ids s k g).map f).length ≤ n := by
  rw [List.length_map];exact ids_len l _ _

theorem slots_len (l : s.length ≤ n) (i) : (slots s i).length ≤ n := by
  rw [slots,List.length_map];exact Nat.le_trans (List.length_filter_le _ _) l

def shapeSize (n : Nat) := 1+n+n+n+n+n+n+n+n+(n*n+n*n)+n*n+n*n
theorem shape_size (l : s.length ≤ n) {k} (hk : k+1 ≤ n) (w d) :
    Depth.Fast.count (pack s w d k) ≤ shapeSize n := by
  unfold Depth.Fast.count Depth.Fast.pool shapeSize
  simp only [pack,List.length_append,List.length_range]
  repeat' first | apply Nat.add_le_add | exact Nat.le_refl _ | exact hk |
    exact field_len l _ _ _ | exact ids_len l _ _ | exact port_le l _ |
    exact flat_le (ids_len l _ _) (fun _ => port_le l _) |
    exact flat_le (ids_len l _ _) (slots_len l)

theorem num_le {i : Nat} (h : i ≤ n) : numberSpace i ≤ n+1 :=
  Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self _) h)

def histSize (n : Nat) := n*(n+1+1)
def tagSize (n : Nat) := 1+(n+1)+histSize n+(n+1)
theorem tag_le {t} (x : small m d t) (a : m ≤ n) (b : d ≤ n) :
    tagSpace t ≤ tagSize n ∧ numberSpace t.site ≤ n+1 ∧ historySpace t.h ≤ histSize n := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at x
  have u := num_le (Nat.le_trans x.1.1.1 a)
  have v := num_le (Nat.le_trans x.1.1.2 a)
  have z : historySpace t.h ≤ histSize n :=
    sum_le (Nat.le_trans x.1.2 b) (fun j e =>
      Nat.add_le_add_right (num_le (Nat.le_trans (x.2 j e) a)) 1)
  unfold tagSpace tagSize;omega

theorem parts (v : Valid m d s) {r} (e : r ∈ s) :
    small m d r.x ∧ small m d r.y ∧ small m d r.z ∧ r.index.natAbs ≤ m := by
  simpa only [legal,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using v.all r e

structure Sized (s : DB) (m d n : Nat) : Prop where
  db : Valid m d s
  len : s.length ≤ n
  mem : m ≤ n
  dep : d ≤ n

theorem Sized.port (h : Sized s m d n) (p) : portSpace (readPort s p) ≤ n*tagSize n := by
  apply sum_le (port_le h.len p)
  intro x e
  obtain ⟨r,rh,eq⟩ := List.mem_filterMap.mp e
  split at eq
  · cases eq;exact (tag_le (parts h.db rh).2.2.1 h.mem h.dep).1
  · contradiction

theorem Sized.free (h : Sized s m d n) (i) :
    ((slots s i).map numberSpace).sum ≤ n*(n+1) := by
  apply sum_le (slots_len h.len _)
  intro x e
  obtain ⟨r,rh,rfl⟩ := List.mem_map.mp e
  exact num_le (Nat.le_trans (parts h.db (List.mem_filter.mp rh).1).2.2.2 h.mem)

def entrySize (n : Nat) :=
  (n+1)+histSize n+tagSize n+tagSize n+n*tagSize n+(n+1)+1+n*(n+1)
def packedSize (n : Nat) :=
  shapeSize n+(n+1)+(n+1)+n*tagSize n+n*(n+1)+
    n*entrySize n+n*entrySize n+n*entrySize n+n*entrySize n+n*entrySize n+n*entrySize n

theorem sum_id {α : Type} [DecidableEq α] {k} {g : Fact → α} {f : α → Nat}
    (h : Sized s m d n) (bound : ∀ r ∈ s, f (g r) ≤ entrySize n) :
    ((ids s k g).map f).sum ≤ n*entrySize n := by
  apply sum_le (ids_len h.len _ _)
  intro x e
  obtain ⟨r,mem,rfl⟩ := from_ids e
  exact bound r mem

theorem packed {w k} (h : Sized s m d n) (hw : w ≤ n) (hk : k+1 ≤ n) :
    evidenceSpace (pack s w d k) ≤ packedSize n := by
  unfold evidenceSpace packedSize
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add
      · apply Nat.add_le_add
        · apply Nat.add_le_add
          · apply Nat.add_le_add
            · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
                (Nat.add_le_add (shape_size h.len hk _ _) (num_le hw)) (num_le h.dep))
                (h.port _)) ?_
              apply sum_le (show (List.range (k+1)).length ≤ n by simpa using hk)
              intro i e;exact num_le (Nat.le_trans (Nat.le_of_lt (List.mem_range.mp e)) hk)
            · simp only [pack,List.map_map]
              apply sum_id h
              intro r e
              have a := tag_le (parts h.db e).1 h.mem h.dep
              have b := h.port (result r.x.site r.x.h)
              simp only [Function.comp_apply,entrySize];omega
          · simp only [pack,List.map_map]
            apply sum_id h
            intro r e
            have a := tag_le (parts h.db e).1 h.mem h.dep
            have j := num_le (Nat.le_trans (parts h.db e).2.2.2 h.mem)
            have b := h.port (field r.x r.index.natAbs)
            simp only [Function.comp_apply,entrySize];omega
        · simp only [pack,List.map_map]
          apply sum_id h
          intro r e
          have a := tag_le (parts h.db e).1 h.mem h.dep
          have c := tag_le (parts h.db e).2.1 h.mem h.dep
          have b := h.port (reply r.x r.y)
          simp only [Function.comp_apply,entrySize,pairSpace];omega
      · simp only [pack]
        apply sum_id h
        intro r e
        have a := tag_le (parts h.db e).1 h.mem h.dep
        have j := num_le (Nat.le_trans (parts h.db e).2.2.2 h.mem)
        simp only [entrySize];omega
    · simp only [pack]
      apply sum_id h
      intro r e
      have a := tag_le (parts h.db e).1 h.mem h.dep
      have c := tag_le (parts h.db e).2.1 h.mem h.dep
      simp only [entrySize,pairSpace];omega
  · simp only [pack,List.map_map]
    apply sum_id h
    intro r e
    have a := tag_le (parts h.db e).1 h.mem h.dep
    have b := h.free r.x.site
    simp only [Function.comp_apply,entrySize];omega

#print axioms packed
end Carry.Gen
