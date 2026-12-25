import Complete
namespace Carry.Work
open Bridge
abbrev len := String.utf8ByteSize
def weight : Fields → Nat
  | [] => 0
  | (k,x)::xs => 1+len k+bytes x+weight xs
theorem rows (xs : Fields) : bytes (fields xs) = 1+weight xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    cases z
    change bytes (.cell (some _) _ (fields xs)) = _
    simp only [bytes,nodes,content,keyWidth,weight,len] at *
    omega

theorem count (xs : Fields) : xs.length ≤ weight xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons z xs ih => cases z;simp only [weight,List.length_cons];omega
theorem unpackWeight (x : E) : 1+weight (unpack x) ≤ bytes x := by
  induction x with
  | cell k x y _ ih =>
    cases k <;> simp only [unpack,weight,bytes,nodes,content,keyWidth,len] at * <;> omega
  | _ => simp only [unpack,weight,bytes,nodes] <;> omega

theorem put (xs : Fields) (k : String) (v : E) :
    weight (write k v xs) ≤ weight xs + (1+len k+bytes v) := by
  induction xs with
  | nil => simp [write,weight]
  | cons z xs ih =>
    cases z
    rw [write];split <;> simp only [weight] <;> omega

def distinct : Fields → Prop
  | [] => True
  | (k,_)::xs => findLast k xs = none ∧ distinct xs

theorem absent {xs k z v} (h : findLast z xs = none) (ne : z ≠ k) :
    findLast z (write k v xs) = none := by
  induction xs with
  | nil => simp [write,findLast,Ne.symm ne]
  | cons t xs ih =>
    obtain ⟨a,b⟩ := t
    rw [findLast] at h
    cases e : findLast z xs <;> rw [e] at h
    · have g : a ≠ z := by intro eq;subst a;simp at h
      rw [write];split
      · simp [findLast,e,Ne.symm ne]
      · simp [findLast,ih e,g]
    · contradiction

theorem preserve {xs} (k v) (h : distinct xs) : distinct (write k v xs) := by
  induction xs with
  | nil => exact ⟨rfl,trivial⟩
  | cons z xs ih =>
    cases z
    rw [distinct] at h
    rw [write];split
    · subst_vars;exact h
    · rename_i ne;exact ⟨absent h.1 ne,ih h.2⟩

theorem replaceOld {xs k old} (v) (h : distinct xs) (found : findLast k xs = some old) :
    weight (write k v xs)+bytes old ≤ weight xs+bytes v := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨a,b⟩ := z
    rw [distinct] at h
    rw [write];rw [findLast] at found
    split
    · subst a;simp [h.1] at found;subst b;simp only [weight];omega
    · rename_i ne
      have t : findLast k xs = some old := by simpa [ne] using found
      have := ih h.2 t
      simp only [weight];omega

/-- A full key scan for findLast. A write stops at the first match. -/
def probe (stop : Bool) (s : String) : Fields → Nat
  | [] => 1
  | (k,_)::xs => 2+len k+len s + if stop && k == s then 0 else probe stop s xs

theorem probes (stop s xs) :
    probe stop s xs ≤ (2+len s)*weight xs+1 := by
  induction xs with
  | nil => simp [probe,weight]
  | cons z xs ih =>
    cases z
    rw [probe,weight,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have ha (k : Nat) : k ≤ (2+len s)*k := Nat.le_mul_of_pos_left _ (by omega)
    split <;> simp only [Nat.add_mul] at * <;> omega

def dictStep (xs : Fields) (z : String × E) := write z.1 z.2 xs
def dictTime (xs : Fields) : Fields → Nat
  | [] => 1
  | (k,v)::ys => 1+probe true k xs + dictTime (write k v xs) ys

theorem dictScan {M} (xs ys : Fields) (h : distinct xs) (size : weight xs + weight ys ≤ M) :
    distinct (ys.foldl dictStep xs) ∧ weight (ys.foldl dictStep xs) ≤ weight xs+weight ys ∧
    dictTime xs ys ≤ (2+(2+M)*M)*ys.length+1 := by
  induction ys generalizing xs with
  | nil => simp [weight,dictTime,h]
  | cons z ys ih =>
    obtain ⟨k,v⟩ := z
    rw [weight] at size
    have u := put xs k v
    obtain ⟨a,b,c⟩ := ih _ (preserve k v h) (by omega)
    have t := Nat.le_trans (probes true k xs) (Nat.add_le_add_right
      (Nat.mul_le_mul (by omega : 2+len k ≤ 2+M) (by omega : weight xs ≤ M)) 1)
    simp only [List.foldl_cons,dictStep,List.length_cons,weight,dictTime,Nat.mul_succ]
    exact ⟨a,by omega,by omega⟩

theorem plain (xs : Fields) (M) (le : weight xs ≤ M) :
    distinct (plainDict xs) ∧ weight (plainDict xs) ≤ weight xs ∧
    dictTime [] xs ≤ (2+(2+M)*M)*xs.length+1 := by
  simpa only [weight,Nat.zero_add] using dictScan (M:=M) [] xs trivial (by simpa [weight])
end Carry.Work
