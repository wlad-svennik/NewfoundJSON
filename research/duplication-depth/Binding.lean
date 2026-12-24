import Fill
namespace Depth

def marked (dup : Bool) (i : Nat) (v : E) :=
  if dup then v.copy i else v
def scatter (dup : Bool) (v : E) (s : E) : List Nat → E
  | [] => s
  | x::xs => .pair x (marked dup x v) (scatter dup v s xs)

inductive Bind : Pat → E → E → E → Prop where
  | leaf : Bind (.bind xs) v s (scatter (decide (1 < xs.length)) v s xs)
  | unpack : a.k = K.arr → a.w = w → Bind ps fs s r →
      Bind (.tuple w ps) (.node a b fs) s r
  | endp : Bind .endp .nil s s
  | next : Bind p a s u → Bind ps b u r → Bind (.next i p ps) (.pair i a b) s r

abbrev UseOK (c : C) (f t : T) (xs : List Nat) :=
  xs.length ≤ c.n ∧ ∀ x ∈ xs, if 1 < xs.length then
     cp c t x ∧ t.up x ∈ c.kid f x else t ∈ c.kid f x

def patOK (c : C) (f : T) : Pat → Target → Bool
  | .bind xs, .one p => decide (∀ t ∈ p, UseOK c f t xs)
  | .tuple w ps, .one p => p.all fun a =>
      if a.k = .arr ∧ a.w = w then patOK c f ps (.row a) else true
  | .endp, .row _ => true
  | .next i p ps, .row a => patOK c f p (.one (c.kid a i)) && patOK c f ps (.row a)
  | _, _ => false

variable {c : C} {f t : T} {v s : E}

theorem scatter_many (ck : copiesOK c) (g : Has c v [t]) (vd : v.data = true)
    (p : Pool c f s) (xs : List Nat)
    (ok : ∀ x ∈ xs, cp c t x ∧ t.up x ∈ c.kid f x) :
    Pool c f (scatter true v s xs) ∧
    (c.n+1)*μ c (scatter true v s xs) ≤ xs.length*μ c v + (c.n+1)*μ c s := by
  induction xs with
  | nil => simp [scatter,p]
  | cons i xs ih =>
    obtain ⟨ci,ki⟩ := ok i (.head _)
    obtain ⟨gi,mi⟩ := copy_one ck vd g ci
    obtain ⟨ps,ms⟩ := ih (fun j hj => ok j (.tail i hj))
    refine ⟨⟨widen gi (by simpa [C.sub] using ki),ps⟩,?_⟩
    simp only [scatter, marked, if_true, μ, Nat.mul_add, List.length_cons, Nat.succ_mul xs.length]
    omega

theorem scatter_ok (ck : copiesOK c) (g : Has c v [t]) (vd : v.data = true)
    (p : Pool c f s) {xs : List Nat} (ok : UseOK c f t xs) :
    let r := scatter (decide (1 < xs.length)) v s xs
    Pool c f r ∧ μ c r ≤ μ c v + μ c s := by
  dsimp only
  by_cases h : 1 < xs.length
  · rw [decide_eq_true h]
    obtain ⟨pr,mr⟩ := scatter_many ck g vd p xs (by simpa [h] using ok.2)
    refine ⟨pr, Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos c.n)⟩
    rw [Nat.mul_add]
    exact Nat.le_trans mr (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_succ_of_le ok.1)) _)
  · cases xs with
    | nil => simp [scatter,p]
    | cons x xs =>
      have e : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      subst xs
      have k : t ∈ c.kid f x := by simpa using ok.2
      exact ⟨⟨widen g (by simpa [C.sub] using k),p⟩,by simp [μ,scatter,marked]⟩

theorem Bind.sound (ck : copiesOK c) {pat a r} (run : Bind pat a s r)
    {z} (d : a.data = true) (v : Good c a z) (p : Pool c f s)
    (ok : patOK c f pat z = true) :
    Pool c f r ∧ μ c r ≤ μ c a + μ c s := by
  induction run generalizing z with
  | leaf =>
    cases z with
    | row => simp [patOK] at ok
    | one =>
      obtain ⟨t,ht,gt⟩ := pickTag d v
      simp only [patOK, decide_eq_true_eq] at ok
      exact scatter_ok ck gt d p (ok t ht)
  | unpack hk hw _ ih =>
    cases z with
    | row => simp [Good,valid] at v
    | one =>
      obtain ⟨⟨ha,_⟩,gs⟩ := node_ok.mp v
      simp only [patOK,List.all_eq_true] at ok
      obtain ⟨pg,m⟩ := ih d gs p (by simpa [hk,hw] using ok _ ha)
      exact ⟨pg,by simp only [μ]; omega⟩
  | endp => exact ⟨p,by simp [μ]⟩
  | next _ _ ia ib =>
    cases z with
    | one => simp [Good,valid] at v
    | row =>
      obtain ⟨⟨_,ga⟩,gb⟩ := pair_ok.mp v
      obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp d
      obtain ⟨oa,ob⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨pa,ma⟩ := ia da ga p oa
      obtain ⟨pb,mb⟩ := ib db gb pa ob
      exact ⟨pb,by simp only [μ]; omega⟩

abbrev LamOK (c : C) (b : Code) (f a : T) :=
  b.body.units ≤ f.w ∧ patOK c f b.pat (.one [a]) = true ∧
  valid c (some f) (b.body.label f.h) (.one (c.res b.out f.h)) = true ∧
  C.sub (c.res b.out f.h) (c.ret f a)

theorem beta (ck : copiesOK c) {b : Code} {a : T} {u r y}
    (hf : f.k = .lam) (h : LamOK c b f a) (gs : Row c s f)
    (d : v.data = true) (gv : Has c v [a])
    (bind : Bind b.pat v s u)
    (fill : Fill u (b.body.label f.h) y r) :
    Has c y (c.ret f a) ∧ μ c y ≤ (1+f.pad)*W c f.h.length + μ c s + μ c v := by
  obtain ⟨sz,pat,body,out⟩ := h
  obtain ⟨p,m⟩ := bind.sound ck d gv (poolRow gs) pat
  obtain ⟨_,g⟩ := fill.typed p body
  have base := Nat.le_trans (label_le c f.h b.body) (Nat.mul_le_mul_right (W c f.h.length)
    (show b.body.units ≤ 1+f.pad by simp [T.pad,hf]; omega))
  have eq := fill.cost c
  exact ⟨widen g out, by omega⟩

end Depth
