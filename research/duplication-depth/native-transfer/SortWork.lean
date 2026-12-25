import MergeWork
namespace Carry.Work
open Bridge

def before (x y : String × E) : Bool := x.1 ≤ y.1

theorem rearrange {xs ys : Fields} (p : xs.Perm ys) : weight xs = weight ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => cases x;rw [weight,weight,ih]
  | swap x y => cases x;cases y;simp only [weight];omega
  | trans _ _ a b => exact a.trans b

theorem append (xs ys : Fields) : weight (xs++ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons z xs ih => cases z;simp [weight,ih,Nat.add_assoc]

def weave : Fields → Fields → Nat
  | [],_ | _,[] => 1
  | x::xs,y::ys => 2+len x.1+len y.1 +
    if before x y then weave xs (y::ys) else weave (x::xs) ys

theorem weave_time {xs ys M} (size : weight xs + weight ys ≤ M) :
    weave xs ys ≤ (2+M)*(xs.length+ys.length)+1 := by
  induction xs,ys using weave.induct with
  | case1 | case2 => rw [weave] <;> first | assumption | omega
  | case3 x xs y ys ih ik =>
    cases x;cases y
    simp only [weight] at size ih ik
    specialize ih (by omega)
    specialize ik (by omega)
    rw [weave]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at *
    split <;> omega

/-- The source equations of List.mergeSort, charging split and list length
    as two traversals and including each string comparison during merge. -/
def sortTime : Fields → Nat
  | [] | [_] => 1
  | a::b::xs =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨a::b::xs,rfl⟩
    let l := lr.1.val
    let r := lr.2.val
    2+2*(a::b::xs).length + sortTime l + sortTime r +
      weave (l.mergeSort before) (r.mergeSort before)
termination_by xs => xs.length
decreasing_by all_goals simp [List.MergeSort.Internal.splitInTwo,List.splitAt_eq];omega

theorem sort_time {xs M n} (size : weight xs ≤ M) (le : xs.length ≤ n) :
    sortTime xs ≤ (10+M)*n*xs.length+1 := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs;simp [sortTime]
  | succ n ih =>
    match xs with
    | [] | [_] => rw [sortTime];omega
    | a::b::xs =>
      let lr := List.MergeSort.Internal.splitInTwo ⟨a::b::xs,rfl⟩
      let l := lr.1.val
      let r := lr.2.val
      have l1 : l.length = (xs.length+2+1)/2 := lr.1.property
      have l2 : r.length = (xs.length+2)/2 := lr.2.property
      have eq : l++r = a::b::xs := by simp [l,r,lr,List.MergeSort.Internal.splitInTwo,List.splitAt_eq]
      have s : weight l + weight r ≤ M := by rw [←append,eq]; exact size
      have t : l.length+r.length = xs.length+2 := by rw [←List.length_append,eq];rfl
      simp only [List.length_cons] at le
      have i := ih (xs:=l) (by omega) (by omega)
      have j := ih (xs:=r) (by omega) (by omega)
      have q := weave_time (M:=M) (xs:=l.mergeSort before) (ys:=r.mergeSort before) (by
        rw [rearrange (List.mergeSort_perm _ _),rearrange (List.mergeSort_perm _ _)];exact s)
      rw [List.length_mergeSort,List.length_mergeSort] at q
      rw [sortTime]
      change 2+2*(xs.length+2)+sortTime l+sortTime r+weave (l.mergeSort before) (r.mergeSort before)
        ≤ (10+M)*(n+1)*(xs.length+2)+1
      rw [Nat.mul_succ (10+M) n,Nat.add_mul ((10+M)*n) (10+M),← t,Nat.mul_add ((10+M)*n),Nat.add_mul 10 M (l.length+r.length)]
      rw [Nat.add_mul] at q
      omega

def sortPrice (M : Nat) := (10+M)*M*M+1
theorem sorted {xs M} (h : weight xs ≤ M) :
    weight (xs.mergeSort before) = weight xs ∧ sortTime xs ≤ sortPrice M :=
  ⟨rearrange (List.mergeSort_perm _ _), Nat.le_trans (sort_time h (Nat.le_trans (count _) h))
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_trans (count _) h)) _)⟩
end Carry.Work
