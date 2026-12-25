import FrontSize
namespace Depth.Fast

def loop (n m : Nat) := 1+n*(m+1)
def unit (n : Nat) := loop n 1
def chain (n : Nat) := 1+unit n+1
def forks (n u : Nat) := loop n (1+loop n (1+unit u+1)+1)
def groupRate (n : Nat) := forks n 1+1+n+n*(1+n)+unit n+2

variable {ev : Evidence} {n : Nat}

theorem sub_time {p q : Port} (l : p.length ≤ n) : (sub p q).ticks ≤ unit n :=
  each_le l (fun _ _ => Nat.le_refl _)
theorem link_time (h : Bound ev n) (f a p) : (link ev.table f a p).ticks ≤ chain n :=
  Nat.add_le_add_right (Nat.add_le_add_left (sub_time (h.ret f a)) 1) 1

theorem group_time (h : Bound ev n) (a f) (p : Pat) (xs : List Target)
    (w : xs.length ≤ n) (l : ∀ x ∈ xs, (cols x).length ≤ n) :
    (group ev.table f (a::pool ev) p xs).ticks ≤ groupRate n*p.raw := by
  induction p generalizing xs with
  | bind us =>
    have e := Nat.le_refl us.length
    refine Nat.le_trans (show _ ≤ forks n us.length from ?_) ?_
    · rw [group]
      apply each_le w;intro x k
      apply Nat.add_le_add_right;apply Nat.add_le_add_left
      apply each_le (l x k);intro t _
      apply Nat.add_le_add_right;apply Nat.add_le_add_left;apply each_le e;intros;exact Nat.le_refl _
    · -- Charge this binder for its own list of uses, once.
      simp only [Pat.raw,groupRate,forks,loop,unit,Nat.mul_add,Nat.add_mul,
        Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
      omega
  | endp =>
    rw [group,Pat.raw,Nat.mul_one]
    exact Nat.le_trans (each_le w (m:=1) (fun _ _ => Nat.le_refl _)) (by change unit n ≤ _;unfold groupRate;omega)
  | tuple d p ih =>
    have m : (a::pool ev).length ≤ n := h.poolLen
    have k : (rows (a::pool ev) d xs).length ≤ n := by
      rw [rows,List.length_map];exact Nat.le_trans (List.length_filter_le _ _) m
    have z := ih _ k (by
      intro x hit;obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit;exact Nat.zero_le _)
    have := Nat.mul_le_mul m (Nat.add_le_add_left w 1)
    rw [group,Pat.raw,Nat.mul_add (groupRate n),Nat.mul_one]
    dsimp only;unfold groupRate at *;omega
  | next i p ps ih ik =>
    have r := ik xs w l
    have q := ih (xs.map (nextCol ev.table i)) (by rwa [List.length_map]) (by
      intro x k;obtain ⟨y,_,rfl⟩ := List.mem_map.mp k
      cases y
      · exact Nat.zero_le _
      · exact h.kid _ _)
    have u : (each xs (fun x => one (!isCol x))).ticks ≤ unit n := each_le w (fun _ _ => Nat.le_refl _)
    simp only [group,both,Pat.raw,Nat.mul_add,Nat.mul_one]
    unfold groupRate at *;omega

def walkRate (n : Nat) :=
  10+unit n+chain n+loop n (loop n (chain n))+loop n (loop n 1)

theorem walk_time (h : Bound ev n) (g e r) :
    (walk ev.table g e r).ticks ≤ walkRate n*cells e := by
  have lo : 1 ≤ walkRate n := by unfold walkRate;omega
  induction e generalizing r with
  | hole i =>
    cases r with
    | row => exact Nat.le_trans lo (by simp [cells])
    | one p =>
      cases g with
      | none => exact Nat.le_trans lo (by simp [cells])
      | some f =>
        rw [walk,cells,Nat.mul_one]
        exact Nat.le_trans (sub_time (h.kid f i)) (by unfold walkRate;omega)
  | nil => cases r <;> exact Nat.le_trans lo (by simp [cells])
  | pair i a b ih ik =>
    cases r with
    | one => exact Nat.le_trans lo (Nat.le_mul_of_pos_right _ (by simp [cells];omega))
    | row t =>
      have := ih (.one (ev.table.kid t i));have z := ik (.row t)
      simp only [walk,both,one,cells,Nat.mul_add,Nat.mul_one];unfold walkRate at *;omega
  | node t b fs ih =>
    cases r with
    | row => exact Nat.le_trans lo (Nat.le_mul_of_pos_right _ (by simp [cells];omega))
    | one p =>
      have := ih (.row t);simp only [walk,both,one,cells,Nat.mul_add,Nat.mul_one];unfold walkRate at *;omega
  | app i j hist a b ih ik | arith i j hist a b ih ik =>
    cases r with
    | row => exact Nat.le_trans lo (Nat.le_mul_of_pos_right _ (by simp [cells];omega))
    | one p =>
      let x := ev.table.res i hist
      let y := ev.table.res j hist
      have e := ih (.one x);have q := ik (.one y)
      have u : (each x (fun f => each y (fun a => link ev.table f a p))).ticks ≤ loop n (loop n (chain n)) :=
        each_le (h.res _ _) (fun _ _ => each_le (h.res _ _) (fun _ _ => link_time h _ _ _))
      have v : (each x (fun f => each y (fun a => one (decide (Factor f a ∧ numTag hist f a ∈ p))))).ticks ≤
          loop n (loop n 1) := each_le (h.res _ _) (fun _ _ => each_le (h.res _ _) (fun _ _ => Nat.le_refl _))
      simp only [walk,both,one,cells,Nat.mul_add,Nat.mul_one]
      simp only [x,y,one] at e q u v;unfold walkRate at *;omega
  | screen t a b ih ik =>
    cases r with
    | row => exact Nat.le_trans lo (Nat.le_mul_of_pos_right _ (by simp [cells];omega))
    | one p =>
      have x := ih (.row t);have z := ik (.one p)
      simp only [walk,both,one,cells,Nat.mul_add,Nat.mul_one];unfold walkRate at *;omega
  | invoke t u a b ih ik =>
    cases r with
    | row => exact Nat.le_trans lo (Nat.le_mul_of_pos_right _ (by simp [cells];omega))
    | one p =>
      have x := link_time h t u p;have z := ih (.one [t]);have k := ik (.one [u])
      simp only [walk,both,cells,Nat.mul_add,Nat.mul_one]
      unfold walkRate at *;omega

end Depth.Fast
