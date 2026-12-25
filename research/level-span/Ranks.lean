/- Rank elimination for additive higher-order majorants.
   The terms are indexed by their denotations in an arbitrary context.
   Substitution is composition of environments. -/
namespace Hierarchy

def D : Nat → Type
  | 0 => Nat
  | i+1 => D i → D i

def K : (i : Nat) → Nat → D i
  | 0, n => n
  | i+1, n => fun _ => K i n

def plus : (i : Nat) → D i → D i → D i
  | 0, a, b => Nat.add a b
  | i+1, a, b => fun x => plus i (a x) (b x)

def read : (i : Nat) → D i → Nat
  | 0, a => a
  | i+1, a => read i (a (K i 0))

@[simp] theorem read_K (i n) : read i (K i n) = n := by
  induction i <;> simp [read, K, *]

@[simp] theorem read_plus (i) (a b : D i) :
    read i (plus i a b) = read i a + read i b := by
  induction i <;> simp [read, plus, *]

abbrev Ctx (X : Type) := ∀ i, (X → D i) → Prop
def empty : Ctx Unit := fun _ _ => False

inductive More {X : Type} (c : Ctx X) (j : Nat) : Ctx (X × D j) where
  | old {i f} : c i f → More c j i (fun x => f x.1)
  | arg : More c j j Prod.snd

/-- Only an application at the ceiling has multiplicative weight.
    For lower ranks the weights are ordinary tree sizes. -/
def wt (h i a b : Nat) := if i = h then (a+1)*(b+1) else a+b+1

inductive B (h : Nat) : {X : Type} → Ctx X → (i : Nat) → (X → D i) → Nat → Prop where
  | var {X : Type} {c : Ctx X} {i f} : c i f → B h c i f 1
  | lit {X : Type} {c : Ctx X} (n : Nat) : B h c 0 (fun _ => n) (n+1)
  | add {X : Type} {c : Ctx X} {i f g a b} : B h c i f a → B h c i g b →
      B h c i (fun x => plus i (f x) (g x)) (a+b+1)
  | lift {X : Type} {c : Ctx X} {i f a} : i ≤ h → B h c 0 f a →
      B h c i (fun x => K i (f x)) (a+1)
  | lam {X : Type} {c : Ctx X} {i f a} : i+1 ≤ h → B h (More c i) i f a →
      B h c (i+1) (fun x y => f (x,y)) (a+1)
  | ap {X : Type} {c : Ctx X} {i f g a b} : i+1 ≤ h →
      B h c (i+1) f a → B h c i g b →
      B h c i (fun x => f x (g x)) (wt h (i+1) a b)
  | le {X : Type} {c : Ctx X} {i f a b} : B h c i f a → a ≤ b → B h c i f b

theorem B.ren {h X c i f n} (t : @B h X c i f n) {Y} {d : Ctx Y}
    (r : Y → X) (ok : ∀ {k g}, c k g → d k (fun y => g (r y))) :
    B h d i (fun y => f (r y)) n := by
  induction t generalizing Y with
  | var v => exact .var (ok v)
  | lit n => exact .lit n
  | add _ _ a b => exact .add (a r ok) (b r ok)
  | lift l _ a => exact .lift l (a r ok)
  | ap l _ _ a b => exact .ap l (a r ok) (b r ok)
  | le _ e a => exact .le (a r ok) e
  | lam l _ a =>
    refine .lam l (a (fun y => (r y.1,y.2)) ?_)
    intro k g v
    cases v with
    | arg => exact .arg
    | old b => exact .old (ok b)

theorem B.wk {h X c i f n} (t : @B h X c i f n) (j) :
    B h (More c j) i (fun y => f y.1) n :=
  t.ren Prod.fst (by intro k g v; exact .old v)

def tower : Nat → Nat → Nat
  | 0, x => x
  | i+1, x => 2 ^ tower i x

theorem tower_mono {x y} (l : x ≤ y) (i) : tower i x ≤ tower i y := by
  induction i with
  | zero => exact l
  | succ i ih => exact Nat.pow_le_pow_right (by decide : 0 < 2) ih

theorem tower_shift (h x) : tower h (2^x) = tower (h+1) x := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (fun t : Nat => 2^t) ih

/-- Retain an additive budget through one elimination pass. -/
inductive Lin (h : Nat) : {X : Type} → Ctx X → (i : Nat) → (X → D i) → Nat → Prop where
  | var {X : Type} {c : Ctx X} {i f} : c i f → Lin h c i f 1
  | lit {X : Type} {c : Ctx X} (n : Nat) : Lin h c 0 (fun _ => n) (n+1)
  | add {X : Type} {c : Ctx X} {i f g a b} : Lin h c i f a → Lin h c i g b →
      Lin h c i (fun x => plus i (f x) (g x)) (a+b+1)
  | lift {X : Type} {c : Ctx X} {i f a} : i ≤ h → Lin h c 0 f a →
      Lin h c i (fun x => K i (f x)) (a+1)
  | lam {X : Type} {c : Ctx X} {i f a} : i+1 ≤ h → Lin h (More c i) i f a →
      Lin h c (i+1) (fun x y => f (x,y)) (a+1)
  | ap {X : Type} {c : Ctx X} {i f g a b} : i+1 ≤ h →
      Lin h c (i+1) f a → Lin h c i g b →
      Lin h c i (fun x => f x (g x)) (a+b+1)
  | le {X : Type} {c : Ctx X} {i f a b} : Lin h c i f a → a ≤ b → Lin h c i f b

theorem Lin.ren {h X c i f n} (t : @Lin h X c i f n) {Y} {d : Ctx Y}
    (r : Y → X) (ok : ∀ {k g}, c k g → d k (fun y => g (r y))) :
    Lin h d i (fun y => f (r y)) n := by
  induction t generalizing Y with
  | var v => exact .var (ok v)
  | lit n => exact .lit n
  | add _ _ a b => exact .add (a r ok) (b r ok)
  | lift l _ a => exact .lift l (a r ok)
  | ap l _ _ a b => exact .ap l (a r ok) (b r ok)
  | le _ e a => exact .le (a r ok) e
  | lam l _ a =>
    refine .lam l (a (fun y => (r y.1,y.2)) ?_)
    intro k g v
    cases v with
    | arg => exact .arg
    | old b => exact .old (ok b)

theorem Lin.wk {h X c i f n} (t : @Lin h X c i f n) (j) :
    Lin h (More c j) i (fun y => f y.1) n :=
  t.ren Prod.fst (by intro k g v; exact .old v)

theorem wt_le (h i a b) : wt h i a b ≤ (a+1)*(b+1) := by
  unfold wt
  split <;> simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] <;> omega

theorem Lin.weight {X h c i f n} (t : @Lin h X c i f n) :
    ∃ s, B h c i f s ∧ s+1 ≤ 2^n := by
  induction t with
  | var v => exact ⟨_,.var v,by decide⟩
  | lit n =>
    refine ⟨_,.lit n,?_⟩
    have : n+1 < 2^(n+1) := Nat.lt_two_pow_self
    omega
  | le _ l ih =>
    obtain ⟨s,t,w⟩ := ih
    exact ⟨_,t,Nat.le_trans w (Nat.pow_le_pow_right (by decide) l)⟩
  | lift l _ ih | lam l _ ih =>
    obtain ⟨s,t,w⟩ := ih
    first | refine ⟨_,.lift l t,?_⟩ | refine ⟨_,.lam l t,?_⟩
    rw [Nat.pow_succ]; omega
  | add _ _ ih jh =>
    obtain ⟨s,t,w⟩ := ih
    obtain ⟨u,v,z⟩ := jh
    refine ⟨_,.add t v,?_⟩
    rw [Nat.pow_succ,Nat.pow_add]
    have := Nat.mul_le_mul w z
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at this
    omega
  | @ap _ _ i _ _ _ _ l _ _ ih jh =>
    obtain ⟨s,t,w⟩ := ih
    obtain ⟨u,v,z⟩ := jh
    refine ⟨_,.ap l t v,?_⟩
    rw [Nat.pow_succ,Nat.pow_add]
    have := Nat.le_trans (wt_le h (i+1) s u) (Nat.mul_le_mul w z)
    have p := Nat.mul_le_mul w z
    have g : 0 < (s+1)*(u+1) := Nat.mul_pos (by omega) (by omega)
    omega

def Pass (h : Nat) {Y : Type} (d : Ctx Y) (i : Nat) (f : Y → D i) (n m : Nat) : Prop :=
  (i ≤ h → Lin h d i f (n*m)) ∧
  (∀ (eq : i = h+1) {g l}, Lin h d h g l →
    Lin h d h (fun y => (eq ▸ f : Y → D (h+1)) y (g y)) (n*(m+l)))

theorem B.lower {X c h i f n} (t : @B (h+1) X c i f n)
    {Y : Type} {d : Ctx Y} (r : Y → X) {m : Nat} (pos : 0 < m)
    (ok : ∀ {j g}, c j g → j ≤ h ∧ Lin h d j (fun y => g (r y)) m) :
    Pass h d i (fun y => f (r y)) n m := by
  induction t generalizing Y m with
  | var v =>
    obtain ⟨l,u⟩ := ok v
    exact ⟨fun _ => by simpa using u,by intro e; omega⟩
  | lit n =>
    exact ⟨fun _ => .le (.lit n) (Nat.le_mul_of_pos_right _ pos),by intro e; omega⟩
  | le _ l ih =>
    have a := ih r pos ok
    exact ⟨fun u => (a.1 u).le (Nat.mul_le_mul_right _ l),
      fun e _ _ b => (a.2 e b).le (Nat.mul_le_mul_right _ l)⟩
  | add _ _ ih jh =>
    have a := ih r pos ok
    have b := jh r pos ok
    constructor
    · intro u
      apply (Lin.add (a.1 u) (b.1 u)).le
      simp only [Nat.add_mul,Nat.one_mul]; omega
    · intro e g l u
      subst_vars
      apply (Lin.add (a.2 rfl u) (b.2 rfl u)).le
      simp only [Nat.add_mul,Nat.one_mul]; omega
  | lift l _ ih =>
    have a := (ih r pos ok).1 (Nat.zero_le _)
    constructor
    · intro u
      apply (Lin.lift u a).le
      rw [Nat.succ_mul]; omega
    · intro e g s u
      subst_vars
      apply (Lin.lift (Nat.le_refl h) a).le
      rw [Nat.succ_mul,Nat.mul_add]; omega
  | @lam X c i f n l _ ih =>
    constructor
    · intro p
      apply Lin.le (Lin.lam p (ih (fun y => (r y.1,y.2)) pos (d := More d i) ?_ |>.1 (by omega)))
      · rw [Nat.succ_mul]; omega
      · intro k g v
        cases v with
        | arg => exact ⟨by omega, .le (.var .arg) pos⟩
        | old b => exact ⟨(ok b).1,(ok b).2.wk i⟩
    · intro e g s u
      have eq : i = h := by omega
      subst i
      refine Lin.le ((ih (fun y => (r y,g y)) (m:=m+s) (by omega) ?_).1 (Nat.le_refl _))
        (Nat.mul_le_mul_right _ (Nat.le_succ _))
      intro k w v
      cases v with
      | arg => exact ⟨by omega, u.le (by omega)⟩
      | old b => exact ⟨(ok b).1,(ok b).2.le (by omega)⟩
  | @ap X c i f g a b l _ _ ih jh =>
    have p : i ≤ h := by omega
    have x := ih r pos ok
    have y := (jh r pos ok).1 p
    refine ⟨fun _ => ?_,by intro e; omega⟩
    by_cases eq : i+1 = h+1
    · have : i = h := by omega
      subst i
      apply (x.2 rfl y).le
      rw [wt, if_pos rfl, Nat.mul_assoc,Nat.succ_mul,Nat.succ_mul]
      rw [Nat.add_comm m]; omega
    · have lt : i+1 ≤ h := by omega
      apply (Lin.ap lt (x.1 lt) y).le
      rw [wt, if_neg eq,Nat.succ_mul,Nat.add_mul]
      omega

theorem Lin.ground {X c i f n h} (t : @Lin h X c i f n)
    (z : h = 0) (x : X) (v : ∀ j g, c j g → False) : read i (f x) ≤ n := by
  induction t with
  | var p => exact (v _ _ p).elim
  | lit n => exact Nat.le_succ _
  | add _ _ ih jh =>
    rw [read_plus]; have := ih x v; have := jh x v; omega
  | lift l _ ih => rw [read_K]; exact Nat.le.step (ih x v)
  | lam l _ _ | ap l _ _ _ _ => omega
  | le _ l ih => exact Nat.le_trans (ih x v) l

theorem Lin.bound {h f n} (t : Lin h empty 0 f n) : read 0 (f ()) ≤ tower h n := by
  induction h generalizing n with
  | zero => exact t.ground rfl () (by intros; contradiction)
  | succ h ih =>
    obtain ⟨s,b,w⟩ := t.weight
    have a := (b.lower (d:=empty) id (m:=1) (by decide) (by intros; contradiction)).1 (Nat.zero_le _)
    rw [Nat.mul_one] at a
    rw [← tower_shift]
    exact ih (a.le (by omega))

theorem B.bound {h f n} (t : B (h+1) empty 0 f n) : read 0 (f ()) ≤ tower h n := by
  have a := (t.lower (d:=empty) id (m:=1) (by decide) (by intros; contradiction)).1 (Nat.zero_le _)
  rw [Nat.mul_one] at a
  exact a.bound

end Hierarchy
