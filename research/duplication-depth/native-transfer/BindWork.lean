import ScopeWork
namespace Carry.Work
open Bridge
theorem keys {p x bs} (h : bindArgs p x = some bs) : keyList bs = names p := by
  induction p,x using bindArgs.induct generalizing bs with
  | case1 _ _ ok | case2 _ _ ok | case3 _ _ ok | case4 _ _ ok =>
    simp only [bindArgs,ok,if_true,if_false] at h <;> cases h <;> rfl
  | case5 => cases h;rfl
  | case6 p q x y ih ik =>
    rw [bindArgs] at h
    cases hx : bindArgs p x <;> rw [hx] at h <;> try contradiction
    cases hy : bindArgs q y <;> rw [hy] at h <;> try contradiction
    cases h
    rw [names,← ih hx,← ik hy];simp [keyList]
  | case7 _ _ a b c d => rw [bindArgs.eq_5 _ _ a b c d] at h;contradiction

def bindingTime : P → E → Nat
  | .hi _, x => 2+walkTime [] 0 x
  | .lo _, x => 2+walkTime [] 0 x+nodes x
  | .cons p q, .cell none x y =>
    1+bindingTime p x+match bindArgs p x with
      | none => 0
      | some bs => bindingTime q y+bs.length
  | _, _ => 1

def bindPrice (M : Nat) := 4+2*M+scopePrice M*M
theorem bind_time {M p x} (h : space p + bytes x ≤ M) :
    bindingTime p x ≤ bindPrice M*pins p := by
  have bp : 2+M+scopePrice M*M ≤ bindPrice M := by unfold bindPrice;omega
  induction p,x using bindingTime.induct with
  | case1 _ x | case2 _ x =>
    have u : nodes x ≤ M := by unfold bytes at h;omega
    have := Nat.le_trans (walk_time (xs:=[]) (x:=x) (d:=0) (M:=M)
      (by rw [volumeNames];omega) (by omega)) (Nat.mul_le_mul_left _ u)
    simp only [bindingTime,pins,Nat.mul_one];omega
  | case3 p q x y ih ik =>
    simp only [space,pins,pBytes,cellSize] at h
    specialize ih (by unfold space;omega)
    rw [bindingTime]
    split
    · rw [pins,Nat.mul_add (bindPrice M),Nat.mul_add (bindPrice M),Nat.mul_one];omega
    · rename_i bs eq
      have t := congrArg List.length (keys eq)
      simp only [keyList,List.length_map] at t
      have := (names_size p).2
      have := ik (by unfold space;omega)
      rw [pins,Nat.mul_add (bindPrice M),Nat.mul_add (bindPrice M),Nat.mul_one];rw [t,← Nat.add_assoc];omega
  | case4 p x a b c =>
    rw [bindingTime.eq_4 p x a b c]
    apply Nat.le_trans (by omega : 1 ≤ bindPrice M)
    exact Nat.le_mul_of_pos_right _ (by cases p <;> simp [pins] <;> omega)

def beta (p : P) (b x : E) : Option E × Nat :=
  let t := bindingTime p x
  match bindArgs p x with
  | none => (none,t)
  | some bs =>
    let r := sub (dict bs) (keyList bs) 0 b
    (some r.1,t+r.2)

def betaPrice (M : Nat) := bindPrice M*M+scopePrice M*M

theorem beta_correct {M p b x} (h : space p+bytes b+bytes x ≤ M) :
    (beta p b x).1 = (bindArgs p x).map (fun bs => replace (dict bs) b) ∧
    (beta p b x).2 ≤ betaPrice M := by
  have t := Nat.le_trans (bind_time (p:=p) (x:=x) (M:=M) (by omega))
    (Nat.mul_le_mul_left _ (by unfold space at h;omega : pins p ≤ M))
  unfold beta betaPrice
  cases eq : bindArgs p x with
  | none => exact ⟨rfl,Nat.le_trans t (Nat.le_add_right _ _)⟩
  | some bs =>
    have u : nodes b ≤ M := by unfold bytes at h;omega
    have w := Nat.le_trans (walk_time (x:=b) (xs:=keyList bs) (d:=0) (M:=M)
      (by rw [keys eq];have := (names_size p).1;omega) (by omega)) (Nat.mul_le_mul_left _ u)
    simp only [sub_eq,Option.map_some]
    exact ⟨rfl,Nat.add_le_add t w⟩
#print axioms beta_correct
end Carry.Work
