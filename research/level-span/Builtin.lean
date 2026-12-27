/- Bounds for the primitive dispatch rules. Reuse the native decimal and
   binary floating-point growth proofs for scalar payloads. -/
import Overlay
import Strings
namespace Hierarchy
noncomputable section
open Bridge Phase Carry

theorem digit_size (x : E) : intDigits x ≤ sz x := by
  cases x <;> try exact Nat.zero_le _
  case lit k s =>
    unfold intDigits
    split
    · simp_all only [E.lit.injEq]; subst_vars; apply Nat.le_trans (digitLe _); simp only [sz];omega
    · exact Nat.zero_le _

theorem scalar_size {op x k v} (r : scalarEval op x = .ok (k,v)) :
    sz (.lit k v) ≤ sz x + floatLimit + 20 := by
  have p : Supports op x (sz x + floatLimit + 8) := by
    constructor
    · intro _;have := digit_size x;omega
    intro u t e _
    subst x
    exact ⟨sz u + 1,sz t + 1,
      Nat.le.step (digit_size u),Nat.le.step (digit_size t),
      by simp only [arr,List.foldr,sz];omega,
      fun _ => by simp only [arr,List.foldr,sz];omega⟩
  obtain ⟨h,g⟩ := scalarBound (by omega) p r
  dsimp at h g
  rw [sz];have := byteLe v;omega

def std (m i : Nat) (a : D i) : D i :=
  bump i (bump i (plus i a a) (floatLimit + 32)) ((m+5) * read i a)
def extra (m : Nat) : (i : Nat) → D i → D i
  | 0, a => a
  | j+1, a => fun b => bump j (iterB j a b m) 1

def builtinB (m : Nat) : (i : Nat) → D i
  | 0 => K 0 2
  | j+1 => fun a => plus j (std m j a) (extra m j a)

variable {m i : Nat} {v f : E} {a : D i}

theorem std_ge (m) (a : D i) : Below i a (std m i a) :=
  (Below.left ..).trans ((raise ..).trans (raise ..))

theorem partial_map {F : D (i+1)} (h : V m (i+1) F f) :
    Acts m i (Info m i) (extra m (i+1) F) (.ap (.fn "Map") f) := by
  intro x v w b q t
  generalize eq : "Map" = name at t
  cases t with
  | map r =>
    have u := map_ready h q
    obtain ⟨g,z⟩ := parts_root u.2 r
    have d := iter_mono (F:=F) (a:=b) (arr_len q)
    exact ⟨grow g (d.trans (raise _ 1)),by
      simp only [extra,bump_num];exact Nat.succ_le_succ (Nat.le_trans z d.read_le)⟩
  | filter | fold => contradiction

/-- Selection preserves even the higher-order behaviour of retained items.
    Nothing is assumed about the predicate apart from its logical bound. -/
theorem sublist_val {xs ys : List E} (s : ys.Sublist xs) (q : V m i a (arr xs)) :
    V m i a (arr ys) ∧ sz (arr ys) ≤ sz (arr xs) := by
  induction s with
  | slnil => exact ⟨q,Nat.le_refl _⟩
  | cons x _ ih =>
    obtain ⟨v,l⟩ := ih (val_tail q)
    exact ⟨v,Nat.le_trans l (by simp only [arr,List.foldr_cons,sz];omega)⟩
  | @cons₂ ys xs x s ih =>
    obtain ⟨v,l⟩ := ih (val_tail q)
    have z : sz (arr (x::ys)) ≤ sz (arr (x::xs)) := by
      change sz (.cell none x (arr ys)) ≤ sz (.cell none x (arr xs))
      rw [sz, sz]; omega
    refine ⟨cell_val (val_head q) v ?_ (Nat.le_trans z q.size),z⟩
    change ar (arr (x::ys)) ≤ m
    rw [ar_arr]
    exact Nat.le_trans (Nat.succ_le_succ s.length_le) (arr_len q)

/-- Use the entire map trace for the tests, even when no element survives.
    iterB starts above the input bound, so it also pays for the sublist. -/
theorem partial_filter {F : D (i+1)} (h : V m (i+1) F f) :
    Acts m i (Info m i) (extra m (i+1) F) (.ap (.fn "Filter") f) := by
  intro x v w b q t
  generalize eq : "Filter" = name at t
  cases t with
  | map | fold => contradiction
  | filter r s =>
    have z := (parts_root (map_ready h q).2 r).2
    have d := iter_mono (F:=F) (a:=b) (arr_len q)
    have base : Below i b (iterB i F b m) :=
      (raise _ (read (i+1) F + 8)).trans (iter_mono (n:=0) (Nat.zero_le m))
    exact ⟨grow (sublist_val s.sublist q).1 (base.trans (raise _ 1)),by
      simp only [extra,bump_num]; exact Nat.succ_le_succ (Nat.le_trans z d.read_le)⟩

theorem partial_fold {F : D (i+1)} (lo : 2 ≤ m) (h : V m (i+1) F f) :
    Acts m i (Info m i) (extra m (i+1) F) (.ap (.fn "Fold") f) := by
  intro x v w b q t
  generalize eq : "Fold" = name at t
  cases t with
  | filter | map => contradiction
  | fold r =>
    have items := val_head (val_tail q)
    have seed := grow_ready (val_ready (val_head q)) (raise _ (read (i+1) F + 8))
    have u := fold_ready (n:=0) h seed items lo
    rw [Nat.zero_add] at u
    obtain ⟨g,z⟩ := parts_root u.2 r
    have d := iter_mono (F:=F) (a:=b) (arr_len items)
    exact ⟨grow g (d.trans (raise _ 1)),by
      simp only [extra,bump_num];exact Nat.succ_le_succ (Nat.le_trans z d.read_le)⟩

def out (m i) (a : D i) := plus i (std m i a) (extra m i a)
theorem out_le (m) (a : D i) : Below i a (out m i a) :=
  (std_ge m a).trans (Below.left ..)
theorem out_sz (m) (a : D i) :
    read i a + read i a + (floatLimit + 32) ≤ read i (out m i a) := by
  simp only [out,std,bump_num,read_plus]; omega

theorem out_strings (m) (a : D i) :
    (m+5) * read i a + 4 ≤ read i (out m i a) := by
  simp only [out,std,bump_num,read_plus]; omega

theorem builtin_act (lo : 2 ≤ m) (op : String) :
    Acts m i (Info m i) (builtinB m (i+1)) (.fn op) := by
  intro x v w a q t
  change V m i (out m i a) v ∧ w ≤ read i (out m i a)
  have s := out_sz m a
  cases t with
  | @keys xs fb l =>
    obtain ⟨z,e⟩ := keys_cost xs fb
    have mult := Nat.mul_le_mul (show 5 ≤ m+5 by omega) q.size
    have t := out_strings m a
    exact ⟨⟨by omega,keys_narrow l,pure_val (keyArray_pure _),keys_info _ _ _ _⟩,by omega⟩
  | join h =>
    have mult := Nat.mul_le_mul (show m+1 ≤ m+5 by omega) q.size
    have r := join_size h q.narrow
    have t := out_strings m a
    refine ⟨⟨by omega,trivial,.lit,?_⟩,by omega⟩
    cases i <;> trivial
  | scalar p r =>
    have := scalar_size r;have := q.size
    refine ⟨⟨by omega,trivial,.lit,?_⟩,by omega⟩
    cases i <;> trivial
  | partialFold u =>
    refine ⟨⟨?_,trivial,.fold q.value,?_⟩,by omega⟩
    · have := q.size;rw [sz,sz];omega
    · apply info_mono (Below.right ..)
      cases i with
      | zero => trivial
      | succ i => rw [Info,Walk];exact partial_fold lo q
  | partialFilter u =>
    refine ⟨⟨?_,trivial,.filter q.value,?_⟩,by omega⟩
    · have := q.size;rw [sz,sz];omega
    · apply info_mono (Below.right ..)
      cases i with
      | zero => trivial
      | succ i => rw [Info,Walk];exact partial_filter q
  | partialMap u =>
    refine ⟨⟨?_,trivial,.map q.value,?_⟩,by omega⟩
    · have := q.size;rw [sz,sz];omega
    · apply info_mono (Below.right ..)
      cases i with
      | zero => trivial
      | succ i => rw [Info,Walk];exact partial_map q
  | merge =>
    have r := fun n => Overlay.merged (n:=n) (val_head q) (val_head (val_tail q))
    exact ⟨grow (r _) ((raise ..).trans ((raise ..).trans (Below.left ..))),by omega⟩
  | branchT r u =>
    obtain ⟨d,b⟩ := lazy_ok (by simp) (val_parts q) (.branchT r u)
    exact ⟨grow d (out_le ..),by omega⟩
  | branchF r u =>
    obtain ⟨d,b⟩ := lazy_ok (by simp) (val_parts q) (.branchF r u)
    exact ⟨grow d (out_le ..),by omega⟩
  | short p g u =>
    obtain ⟨d,b⟩ := lazy_ok (List.mem_cons_of_mem _ p) (val_parts q) (.short p g u)
    exact ⟨grow d (out_le ..),by omega⟩
  | both p g u v =>
    obtain ⟨d,b⟩ := lazy_ok (List.mem_cons_of_mem _ p) (val_parts q) (.both p g u v)
    exact ⟨grow d (out_le ..),by omega⟩

theorem builtin_ready (lo : 2 ≤ m) (i op) : Ready m i (builtinB m i) (.fn op) := by
  apply val_ready
  refine ⟨?_,trivial,.fn,?_⟩
  · cases i with
    | zero => exact Nat.le_refl 2
    | succ j =>
      rw [read]
      exact Nat.le_trans (by rw [sz];omega) (out_sz m (K j 0))
  · cases i with
    | zero => trivial
    | succ j => rw [Info,Walk];exact builtin_act lo op

/-- A separator can be copied many times. The count is bounded by the
    external width parameter, so ground addition suffices at every rank. -/
theorem Paid.repeatGround {X} {c : Ctx X} {h} {a : F X 0}
    (u : Paid h c 0 a) {p} (pp : Poly p) :
    Paid h c 0 (fun n x => p n * read 0 (a n x)) := by
  obtain ⟨f,pf,build⟩ := u
  refine ⟨_,.add (.const 1) (.mul pp (.add pf (.const 1))), ?_⟩
  intro n
  suffices ∀ k : Nat, B h c 0 (fun x => k * read 0 (a n x)) (1 + k * (f n + 1)) from this (p n)
  intro k
  induction k with
  | zero => simp only [Nat.zero_mul,Nat.add_zero]; exact .lit 0
  | succ k ih =>
    simp only [Nat.succ_mul]
    exact (B.add ih (build n)).le (by omega)

theorem paid_builtin {X} {c : Ctx X} {h} (l : i ≤ h) :
    Paid h c i (fun n _ => builtinB n i) := by
  cases i with
  | zero => exact .lit (.const 2) 0 l
  | succ j =>
    apply Paid.lam (c:=c) (f:=fun n x => out n j x.2) l
    have v : Paid h (More c j) j (fun _ x => x.2) := .var .arg
    have le : j ≤ h := by omega
    have copies := ((v.q le).repeatGround (.add .input (.const 5))).up le
    refine (((v.add v).add (.lit (.const _) j le)).add copies).add ?_
    cases j with
    | zero => exact v
    | succ j =>
      have f := (paid_iter (i:=j) (c:=More c (j+1)) l).ap v l
      apply Paid.lam (c:=More c (j+1)) (f:=fun n x => bump j (iterB j x.1.2 x.2 n) 1) (by omega)
      exact ((f.wk j).ap (.var .arg) (by omega)).add (.lit (.const 1) j (by omega))
end
end Hierarchy
