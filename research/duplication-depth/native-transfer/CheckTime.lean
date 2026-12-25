import GroupTime
namespace Depth.Fast

def pairBill (x y : Nat) := x+y+1
theorem pair_le {x y : Test} {i j} (a : x.ticks ≤ i) (b : y.ticks ≤ j) :
    (both x y).ticks ≤ pairBill i j := Nat.add_le_add_right (Nat.add_le_add a b) _
variable {ev : Evidence} {n : Nat}

def iterRate (n : Nat) :=
  pairBill 1 (loop n (pairBill 1 (loop n (pairBill 1 (loop n (chain n))))))
theorem iter_time (h : Bound ev n) (f a) : (iterate ev.table f a).ticks ≤ iterRate n := by
  unfold iterate iterRate
  apply pair_le (Nat.le_refl _)
  apply each_le (h.kid _ _);intro g _
  apply pair_le (Nat.le_refl _)
  apply each_le (by rw [List.length_range];exact Nat.le_trans (Nat.min_le_right _ _) h.keys)
  intro i _
  apply pair_le (Nat.le_refl _)
  apply each_le (h.kid _ _);intros;exact link_time h _ _ _

def screenRate (n : Nat) :=
  1 + pairBill 1 (pairBill (loop (n+1) 1)
    (pairBill (loop n (loop n (pairBill 1 (loop n (chain n)))))
      (loop n (loop n (loop n (pairBill 1 (unit n)))))))

theorem screen_time (h : Bound ev n) (f a) : (screen ev.table f a).ticks ≤ screenRate n := by
  unfold screen screenRate
  split
  · rename_i l
    have b := Nat.le_trans l h.keys
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply pair_le (Nat.le_refl _)
    apply pair_le
    · exact each_le (by rw [List.length_range];omega) fun _ _ => Nat.le_refl _
    apply pair_le
    · apply each_le (h.kid _ _);intro g _
      apply each_le (by rw [List.length_range];exact b);intro i _
      apply pair_le (Nat.le_refl _)
      exact each_le (h.kid _ _) (fun _ _ => link_time h _ _ _)
    · apply each_le (by rw [List.length_range];exact b);intro i hi
      have := List.mem_range.mp hi
      apply each_le (by rw [List.length_range];omega);intro j _
      apply each_le (by rw [List.length_range];omega);intro r _
      exact pair_le (Nat.le_refl _) (sub_time (h.kid _ _))
  · exact Nat.le_add_right _ _

def turnRate (n : Nat) :=
  1+loop n (pairBill 1 (pairBill (unit n) (pairBill (unit n) (chain n))))
def foldRate (n : Nat) :=
  pairBill (unit n) (loop n (pairBill 1 (loop n (turnRate n))))

theorem turn_time (h : Bound ev n) (f a g t) :
    (turns ev.table f a g t).ticks ≤ turnRate n := by
  unfold turns turnRate
  split
  · split
    · rename_i l
      apply Nat.le_trans _ (Nat.le_add_left _ _)
      apply each_le (by rw [List.length_range]; exact Nat.le_trans l h.keys)
      intro i _
      exact pair_le (Nat.le_refl _) (pair_le (sub_time (h.ret _ _))
        (pair_le (sub_time (h.kid _ _)) (link_time h _ _ _)))
    · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

theorem fold_time (h : Bound ev n) (f a) :
    (foldCheck ev.table f a).ticks ≤ foldRate n := by
  apply pair_le (sub_time (h.kid _ _))
  apply each_le (h.kid _ _);intro g _
  apply pair_le (Nat.le_refl _)
  exact each_le (h.kid _ _) fun _ _ => turn_time h _ _ _ _

def copyRate (n : Nat) := loop n (pairBill 1 (loop n (unit n)))
theorem copy_time (h : Bound ev n) : (copies ev.table).ticks ≤ copyRate n := by
  apply each_le h.copies;intro z _
  apply pair_le (Nat.le_refl _)
  apply each_le h.keys;intro i _
  split
  · apply each_le (h.kid _ _);intros;exact Nat.le_refl _
  · exact Nat.le_add_right _ _

def mergeRate (n : Nat) := loop n (loop n (pairBill (unit n) (loop n (loop n 1))))
theorem merge_time (h : Bound ev n) : (merges ev.table).ticks ≤ mergeRate n := by
  apply each_le h.merges;intro z _
  apply each_le h.keys;intro i _
  apply pair_le (sub_time (h.kid _ _))
  apply each_le (h.kid _ _);intro x _
  apply each_le (h.kid _ _);intros;exact Nat.le_refl _

def lambdaRate (n m : Nat) := pairBill 1 (pairBill (groupRate n*m) (pairBill (walkRate n*m) (unit n)))
theorem lambda_time {m} (h : Bound ev n) {b : Code} (small : codeMass b ≤ m) (f a) :
    (one (decide (b.body.units ≤ f.w)) &&&? pattern ev f a b.pat &&&?
    walk ev.table (some f) (b.body.label f.h) (.one (ev.table.res b.out f.h)) &&&?
    sub (ev.table.res b.out f.h) (ev.table.ret f a)).ticks ≤ lambdaRate n m := by
  unfold codeMass at small
  apply pair_le (Nat.le_refl _)
  apply pair_le
  · apply Nat.le_trans (group_time h a f b.pat [.one [a]] h.pos _)
    · exact Nat.mul_le_mul_left _ (by omega)
    · simp [cols,h.pos]
  apply pair_le
  · apply Nat.le_trans (walk_time h _ _ _)
    rw [label_cells];exact Nat.mul_le_mul_left _ (by omega)
  exact sub_time (h.res _ _)

def callRate (n m : Nat) :=
  1+lambdaRate n m+loop n (loop n (chain n))+iterRate n+screenRate n+foldRate n+m+pairBill (unit n) (unit n)+loop n (loop n 1)

theorem call_time {m} (h : Bound ev n) (P : Program) (s : ∀ i, codeMass (P i) ≤ m)
    (f a) : (call P ev f a).ticks ≤ callRate n m := by
  unfold call callRate
  dsimp only
  cases f.k <;> dsimp only <;> try (change 1 ≤ _;omega)
  · exact Nat.le_trans (lambda_time h (s _) f a) (by omega)
  · refine Nat.le_trans (show _ ≤ loop n (loop n (chain n)) from ?_) (by omega)
    apply each_le h.keys;intro i _
    apply each_le (h.kid _ _);intro g _
    split
    · exact link_time h _ _ _
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · split
    · exact Nat.le_trans (iter_time h f a) (by omega)
    · change 1 ≤ _;omega
  · split
    · exact Nat.le_trans (pair_le (sub_time (h.kid a 1)) (sub_time (h.kid a 2))) (by omega)
    · change 1 ≤ _;omega
  · split
    · refine Nat.le_trans (show _ ≤ loop n (loop n 1) from ?_) (by omega)
      apply each_le (h.kid _ _);intro x _
      apply each_le (h.kid _ _);intros;exact Nat.le_refl _
    · change 1 ≤ _;omega
  · split
    · exact Nat.le_trans (screen_time h f a) (by omega)
    · change 1 ≤ _;omega
  · have v := s a.site
    unfold codeMass at v
    change 1 + (P a.site).pat.raw ≤ _
    omega
  · split
    · exact Nat.le_trans (fold_time h f a) (by omega)
    · change 1 ≤ _;omega

def charge (n m : Nat) := pairBill 1
  (pairBill (pairBill (copyRate n) (pairBill (mergeRate n) (loop n (callRate n m)))) (walkRate n*m))

theorem check_time {m} {e : Expr} (d) (h : Bound ev n) (le : envelope (span e) ≤ m) :
    (verify e.lower d ev).ticks ≤ charge n m := by
  apply pair_le (Nat.le_refl _)
  apply pair_le
  · apply pair_le (copy_time h)
    apply pair_le (merge_time h)
    apply each_le h.calls
    intro z _
    exact call_time h _ (fun i => Nat.le_trans (get_bound e i) le) _ _
  apply Nat.le_trans (walk_time h _ _ _)
  rw [label_cells]
  have t := total_bound e;unfold total at t;unfold envelope at le
  exact Nat.mul_le_mul_left _ (show cells e.skeleton ≤ m by omega)

#print axioms check_time
end Depth.Fast
