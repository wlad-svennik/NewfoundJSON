import DictWork
namespace Carry.Work
open Bridge

/-- One scan uses a strict pair of the returned fields and accumulated work.
    Only a collision actually invokes the recursive callback. -/
abbrev Combine := E → E → E × Nat
def step (f : Combine) (acc : Fields) (k : String) (y : E) :=
  match findLast k acc with
  | none => (y,0)
  | some v => f v y

def sweep (f : Combine) (acc : Fields) : Fields → Fields × Nat
  | [] => (acc,1)
  | (k,y)::ys =>
    let a := step f acc k y
    let r := sweep f (write k a.1 acc) ys
    (r.1,2+probe false k acc+probe true k acc+a.2+r.2)

def layer (f : Combine) (xs ys : Fields) : Fields × Nat :=
  let z := sweep f (plainDict xs) ys
  (z.1,dictTime [] xs + z.2)

def nest : Nat → Combine
  | 0, _, y => (y,1)
  | n+1, .obj x, .obj y =>
    let z := layer (nest n) (unpack x) (unpack y)
    (.obj (fields z.1), 3+bytes x+bytes y+z.1.length+z.2)
  | _+1, _, y => (y,1)

def stepVal (g : E → E → E) (acc : Fields) (z : String × E) :=
  write z.1 (match findLast z.1 acc with | some old => g old z.2 | none => z.2) acc

theorem sweep_value (f : Combine) (g : E → E → E) (same : ∀ a b, (f a b).1 = g a b)
    (xs ys) : (sweep f xs ys).1 = ys.foldl (stepVal g) xs := by
  induction ys generalizing xs with
  | nil => rfl
  | cons z ys ih =>
    obtain ⟨k,y⟩ := z
    simp only [sweep,ih,List.foldl_cons,stepVal,step]
    cases findLast k xs <;> simp [same]

theorem layer_value (f : Combine) (g : E → E → E) (same : ∀ a b, (f a b).1 = g a b)
    (xs ys) : (layer f xs ys).1 = scan g xs ys :=
  sweep_value f g same (plainDict xs) ys

theorem nest_value (n x y) : (nest n x y).1 = nested n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    by_cases h : ∃ a b, x = .obj a ∧ y = .obj b
    · obtain ⟨_,_,rfl,rfl⟩ := h
      rw [nest.eq_2,nested.eq_2]
      simp only [layer_value (nest n) (nested n) ih]
    · have ne : ∀ a b, x = .obj a → y = .obj b → False :=
        fun a b ha hb => h ⟨a,b,ha,hb⟩
      rw [nest.eq_3 _ _ _ ne,nested.eq_3 _ _ _ ne]

def price (M : Nat) := 20+5*M+4*((2+M)*M)+(2+(2+M)*M)*M
def Within (f : Combine) (M : Nat) :=
  ∀ x y, bytes x+bytes y ≤ M →
    bytes (f x y).1 ≤ bytes x+bytes y ∧ (f x y).2 ≤ price M * bytes y

theorem step_bound {f M} (ih : Within f M) {xs k y} (d : distinct xs)
    (le : weight xs+bytes y ≤ M) :
    weight (write k (step f xs k y).1 xs) ≤ weight xs+(1+len k+bytes y) ∧
    (step f xs k y).2 ≤ price M * bytes y := by
  unfold step
  cases h : findLast k xs with
  | none => exact ⟨put _ _ _,Nat.zero_le _⟩
  | some a =>
    have small : bytes a ≤ weight xs := by
      have aux (u : Fields) (m : (k,a) ∈ u) : bytes a ≤ weight u := by
        induction u with
        | nil => contradiction
        | cons z u l =>
          cases z;rw [weight]
          rcases List.mem_cons.mp m with eq|mem
          · cases eq;omega
          · have := l mem;omega
      exact aux _ (find_mem h)
    have t := ih a y (by omega)
    have z := replaceOld (f a y).1 d h
    exact ⟨by dsimp only;omega,t.2⟩

theorem sweep_bound {f M} (ih : Within f M) {xs ys} (d : distinct xs)
    (le : weight xs+weight ys ≤ M) :
    weight (sweep f xs ys).1 ≤ weight xs+weight ys ∧
    (sweep f xs ys).2 ≤ price M*weight ys+1 := by
  induction ys generalizing xs with
  | nil => simp [sweep,weight]
  | cons z ys ind =>
    obtain ⟨k,y⟩ := z
    rw [weight] at le
    obtain ⟨a,b⟩ := step_bound (k:=k) (y:=y) ih d (by omega)
    obtain ⟨c,e⟩ := ind (preserve k (step f xs k y).1 d) (by omega)
    have p (s) := Nat.le_trans (probes s k xs) (Nat.add_le_add_right
      (Nat.mul_le_mul (by omega : 2+len k ≤ 2+M) (by omega : weight xs ≤ M)) 1)
    have r := p true;have t := p false
    have z : 4+2*((2+M)*M) ≤ price M := by unfold price;omega
    rw [sweep,weight]
    dsimp only
    rw [Nat.mul_add (price M),Nat.mul_add (price M),Nat.mul_add (price M),Nat.mul_one]
    constructor <;> omega

theorem layer_bound {f M} (ih : Within f M) {xs ys} (le : weight xs+weight ys ≤ M) :
    weight (layer f xs ys).1 ≤ weight xs+weight ys ∧
    (layer f xs ys).2 ≤ (2+(2+M)*M)*M+2+price M*weight ys := by
  obtain ⟨a,b,c⟩ := plain xs M (by omega)
  obtain ⟨g,h⟩ := sweep_bound (ys:=ys) ih a (by omega)
  have := Nat.mul_le_mul_left (2+(2+M)*M) (show xs.length ≤ M by have := count xs;omega)
  simp only [layer];constructor <;> omega

theorem positive (x : E) : 1 ≤ bytes x := by cases x <;> simp only [bytes,nodes] <;> omega
theorem cheap (M : Nat) (y : E) : 1 ≤ price M * bytes y :=
  Nat.mul_pos (by unfold price;omega) (positive y)

theorem nest_bound (M n) : Within (nest n) M := by
  induction n with
  | zero => intro x y _;exact ⟨Nat.le_add_left _ _,cheap _ _⟩
  | succ n ih =>
    intro x y le
    by_cases h : ∃ a b, x = .obj a ∧ y = .obj b
    · obtain ⟨x,y,rfl,rfl⟩ := h
      rw [nest.eq_2]
      have ha := unpackWeight x;have hb := unpackWeight y
      have obj (z) : bytes (.obj z) = 1+bytes z := by simp [bytes,nodes,content,Nat.add_assoc]
      rw [obj,obj] at le
      obtain ⟨c,e⟩ := layer_bound (xs:=unpack x) (ys:=unpack y) ih (by omega)
      have := count (layer (nest n) (unpack x) (unpack y)).1
      have l := Nat.mul_le_mul_left (price M) hb
      rw [Nat.mul_add,Nat.mul_one] at l
      dsimp only
      rw [obj,rows,obj,obj,Nat.mul_add (price M),Nat.mul_one]
      have cost : 10+4*M+(2+(2+M)*M)*M ≤ price M := by unfold price;omega
      constructor <;> omega
    · have ne : ∀ a b, x = .obj a → y = .obj b → False :=
        fun a b ha hb => h ⟨a,b,ha,hb⟩
      rw [nest.eq_3 _ _ _ ne]
      exact ⟨Nat.le_add_left _ _,cheap _ _⟩

def merged (n : Nat) (xs ys : Fields) (f g : Fallback) : E × Nat :=
  let r := layer (nest n) xs ys
  (table r.1 (g.or f), 4+2*ys.length+weight ys+r.1.length+r.2)

theorem merge_correct {M} (n xs ys f g) (h : weight xs+weight ys ≤ M) :
    (merged n xs ys f g).1 = deepMerge n xs ys f g ∧
    (merged n xs ys f g).2 ≤ price M * (M+1) := by
  simp only [merged,deepMerge,layer_value (nest n) (nested n) (nest_value n)]
  refine ⟨trivial,?_⟩
  obtain ⟨a,b⟩ := layer_bound (xs:=xs) (ys:=ys) (nest_bound M n) h
  rw [layer_value _ _ (nest_value n)] at a
  have := count (scan (nested n) xs ys)
  have := count ys
  have c : 10+4*M+(2+(2+M)*M)*M ≤ price M := by unfold price;omega
  have := Nat.mul_le_mul_left (price M) (by omega : weight ys ≤ M)
  rw [Nat.mul_succ];omega
#print axioms merge_correct
end Carry.Work
