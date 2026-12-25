import WholeCost

namespace Carry.Gen
open Depth
inductive Rel where
  | res | kid | call | ret | copy | merge | capture
  deriving DecidableEq, Repr

/-- Three tag registers suffice for a return fact (callee, argument,
    result). Unused registers in other instructions hold a fixed scalar. -/
structure Fact where
  rel : Rel
  x : T
  y : T
  z : T
  index : Int
  deriving DecidableEq, Repr

abbrev DB := List Fact

def small (m d : Nat) (t : T) : Bool :=
  t.site ≤ m && t.w ≤ m && t.h.length ≤ d && t.h.all (fun j => decide (j.natAbs ≤ m))
def legal (m d : Nat) (r : Fact) : Bool :=
  small m d r.x && small m d r.y && small m d r.z && r.index.natAbs ≤ m

def letters (m : Nat) := 2*(m+1)
def tagCount (m d : Nat) := 13*(m+1)*((1+letters m)^d)*(m+1)
def capacity (m d : Nat) := 7*tagCount m d*tagCount m d*tagCount m d*letters m

/-- The cover is only used in proofs. The algorithm never enumerates it. -/
def cross {α β γ : Type} (as : List α) (bs : List β) (f : α → β → γ) :=
  as.flatMap fun a => bs.map (f a)
theorem hit {α β γ : Type} {a : α} {b : β} {as bs} (f : α → β → γ)
    (u : a ∈ as) (v : b ∈ bs) : f a b ∈ cross as bs f :=
  List.mem_flatMap.mpr ⟨a,u,List.mem_map.mpr ⟨b,v,rfl⟩⟩
@[simp] theorem cross_len {α β γ : Type} (as : List α) (bs : List β) (f : α → β → γ) :
    (cross as bs f).length = as.length*bs.length := by
  induction as with
  | nil => simp [cross]
  | cons a as ih =>
    unfold cross at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def alphabet (m : Nat) :=
  ((List.range (m+1)).map Int.ofNat) ++ ((List.range (m+1)).map fun i : Nat => -(i:Int))
theorem alpha_len (m) : (alphabet m).length = letters m := by
  simp [alphabet,letters];omega
theorem alpha_hit {i : Int} {m} (h : i.natAbs ≤ m) : i ∈ alphabet m := by
  unfold alphabet
  cases i with
  | ofNat n => change n ≤ m at h;exact List.mem_append_left _ (List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩)
  | negSucc n => change n+1 ≤ m at h;exact List.mem_append_right _ (List.mem_map.mpr ⟨n+1,List.mem_range.mpr (by omega),rfl⟩)

def histories (m : Nat) : Nat → List H
  | 0 => [[]]
  | d+1 => [] :: cross (alphabet m) (histories m d) List.cons
theorem hist_len (m d) : (histories m d).length ≤ (1+letters m)^d := by
  induction d with
  | zero => simp [histories]
  | succ d ih =>
    rw [histories,List.length_cons,cross_len,alpha_len,Nat.pow_succ,Nat.mul_comm _ (1+_),Nat.add_mul,Nat.one_mul]
    have := Nat.mul_le_mul_left (letters m) ih
    have : 0 < (1+letters m)^d := Nat.pow_pos (by omega)
    omega
theorem hist_hit {m d} {h : H} (l : h.length ≤ d)
    (v : ∀ j ∈ h, Int.natAbs j ≤ m) : h ∈ histories m d := by
  induction d generalizing h with
  | zero => simp_all [histories]
  | succ d ih =>
    cases h with
    | nil => simp [histories]
    | cons j h =>
      rw [histories]
      exact .tail _ (hit List.cons (alpha_hit (v j (.head _)))
        (ih (by simpa using l) (fun k e => v k (.tail _ e))))

def kinds := [K.scalar,.lam,.obj,.arr,.map,.part,.cond,.merge,.test,.filter,.select,.fold,.reducer]
def tags (m d : Nat) :=
  cross (cross (cross kinds (List.range (m+1)) T.mk) (histories m d) (fun f h => f h))
    (List.range (m+1)) (fun f w => f w)
theorem tags_len (m d) : (tags m d).length ≤ tagCount m d := by
  simp only [tags,cross_len,List.length_range,tagCount,show kinds.length = 13 by rfl]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hist_len m d))
theorem tag_hit {m d t} (h : small m d t) : t ∈ tags m d := by
  rcases t with ⟨k,i,p,w⟩
  simp only [small,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have c : k ∈ kinds := by cases k <;> simp [kinds]
  exact hit (fun f w => f w) (hit (fun f h => f h) (hit T.mk c
    (List.mem_range.mpr (Nat.lt_succ_of_le h.1.1.1))) (hist_hit h.1.2 h.2))
    (List.mem_range.mpr (Nat.lt_succ_of_le h.1.1.2))

def labels := [Rel.res,.kid,.call,.ret,.copy,.merge,.capture]
def cover (m d : Nat) :=
  let u := tags m d
  cross (cross (cross (cross labels u Fact.mk) u (fun f y => f y)) u (fun f z => f z))
    (alphabet m) (fun f j => f j)
theorem cover_len (m d) : (cover m d).length ≤ capacity m d := by
  simp only [cover,cross_len,alpha_len,capacity,show labels.length = 7 by rfl]
  have t := tags_len m d
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ t) t) t)
set_option maxHeartbeats 1000000 in
theorem in_cover {m d f} (h : legal m d f) : f ∈ cover m d := by
  rcases f with ⟨k,x,y,z,i⟩
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
  have a : k ∈ labels := by cases k <;> simp [labels]
  exact hit (fun f j => f j) (hit (fun f z => f z) (hit (fun f y => f y)
    (hit Fact.mk a (tag_hit h.1.1.1)) (tag_hit h.1.1.2)) (tag_hit h.1.2)) (alpha_hit h.2)

structure Valid (m d : Nat) (xs : DB) : Prop where
  unique : xs.Nodup
  all : ∀ f ∈ xs, legal m d f = true

theorem Valid.size {m d xs} (v : Valid m d xs) : xs.length ≤ capacity m d :=
  Nat.le_trans (Depth.Fast.sub_length v.unique (fun {_} h => in_cover (v.all _ h))) (cover_len m d)

#print axioms Valid.size
end Carry.Gen
