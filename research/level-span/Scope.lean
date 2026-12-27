/- Interpret high binders at their assigned level and pure low binders at
   each use level. Tuple patterns and shadowing use the actual named substitution. -/
import Stable
namespace Hierarchy
open Bridge LevelSpan Phase

def castBound (i j : Nat) (a : D i) : D j :=
  if h : i = j then h ▸ a else K j (read i a)

theorem unused {p x} (s : Scope) (d k) (h : x ∉ names p) :
    enter d p s x k = s x k := by
  induction p generalizing s <;> simp [names] at h
  case cons i j => rw [enter,i _ h.1,j _ h.2]
  all_goals simp [enter, *]

theorem matched {i j : Nat} {s : Scope} {p : P} {x} {base : Int}
    (mem : x ∈ names p)
    (use : enter (base-i) p s x (base-j) = true)
    {n v bs} {a : D i} (hv : V n i a v) (mt : bindArgs p v = some bs) :
    ∃ y, dict bs x = some y ∧ V n j (castBound i j a) y := by
  induction p generalizing s v bs with
  | nil => contradiction
  | hi z =>
    simp [names] at mem
    subst z
    simp [enter] at use
    have : i = j := by omega
    subst j
    rw [bindArgs] at mt;split at mt <;> try contradiction
    cases mt
    exact ⟨v,by simp [dict],by simpa [castBound] using hv⟩
  | lo z =>
    simp [names] at mem
    subst z
    rw [bindArgs] at mt;split at mt <;> try contradiction
    rename_i h
    cases mt
    refine ⟨v,by simp [dict],?_⟩
    by_cases e : i = j
    · subst j; simpa [castBound] using hv
    simp only [castBound,dif_neg e]
    exact from_data (Bool.and_eq_true_iff.mp h).2 hv.narrow hv.size _
  | cons p q ip iq =>
    cases v <;> try contradiction
    case cell k u t =>
      cases k <;> try contradiction
      simp only [bindArgs,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at mt
      obtain ⟨l,hl,r,hr,rfl⟩ := mt
      rw [enter] at use
      by_cases b : x ∈ names p
      · obtain ⟨y,e,f⟩ := ip b use (val_head hv) hl
        exact ⟨y,by rw [dict_append,e];rfl,f⟩
      rw [unused _ _ _ b] at use
      rw [names] at mem
      obtain ⟨y,e,f⟩ := iq ((List.mem_append.mp mem).resolve_left b) use (val_tail hv) hr
      have h : dict l x = none := by
        cases r : dict l x with
        | none => rfl
        | some u =>
          have m := (binding hl nilEnv).1
          exact (b (m ▸ dict_mem.mpr ⟨u,r⟩)).elim
      exact ⟨y,by rw [dict_append,h,e];rfl,f⟩

abbrev World (X : Type) := Nat → Defs → X → Dict → Prop

def soundWorld {X} (R : World X) :=
  ∀ {n σ x d}, R n σ x d → fits d

def covered (h : Nat) (k : Nat) (b : Band) :=
  0 ≤ (k : Int) + b.1 ∧ (k : Int) + b.2 ≤ (h : Int)

def Estimate (h : Nat) {X} (c : Ctx X) (R : World X) (j : Nat)
    (E' : Defs → Dict → E) :=
  ∃ f, Paid h c j f ∧ ∀ {n σ x d}, 2 ≤ n → R n σ x d →
    Ready n j (f n x) (E' σ d)

def LocalsOK (h : Nat) {X} (c : Ctx X) (R : World X) (base : Int) (s : Scope) :=
  ∀ x j, j ≤ h → s x (base-j) = true →
    Estimate h c R j (fun _ d => replace d (.v x))

def GlobalOK (h : Nat) {X} (c : Ctx X) (R : World X) (g : Known) (δ : Cache) :=
  ∀ x j, j ≤ h → g x = true → covered h j (δ x) →
    (∀ {n σ y d}, 2 ≤ n → R n σ y d → Stable (σ x)) ∧
    Estimate h c R j (fun σ _ => .ref x (σ x))

def extendD (p : P) (d : Dict) (bs : Bindings) :=
  combineD (hide (names p) d) (dict bs)

inductive Extend {X} (R : World X) (p : P) (i : Nat) : World (X × D i) where
  | raw {n σ x d} : R n σ x d →
      Extend R p i n σ (x,K i 1) (hide (names p) d)
  | bound {n σ x d a v bs} : R n σ x d → V n i a v → bindArgs p v = some bs →
      Extend R p i n σ (x,a) (extendD p d bs)

variable {X : Type} {h i : Nat} {p : P} {R : World X} {c : Ctx X}
  {g : Known} {δ : Cache} {base : Int} {s : Scope}

theorem extend_ok (r : soundWorld R) : soundWorld (Extend R p i) := by
  intro n σ x d v
  cases v with
  | raw a => exact hide_fits (r a) _
  | bound a _ u =>
    intro k y e
    unfold extendD combineD at e
    rename_i d1 _ _ _ _
    cases z : hide (names p) d1 k with
    | none => rw [z] at e; exact (binding u nilEnv).2.1 k y e
    | some t =>
      rw [z] at e
      cases e
      exact hide_fits (r a) _ k _ z

theorem global_wk (a : GlobalOK h c R g δ) :
    GlobalOK h (More c i) (Extend R p i) g δ := by
  intro x j l u z
  obtain ⟨s,f,t,w⟩ := a x j l u z
  refine ⟨?_,_,t.wk i,?_⟩
  · intro n σ y d hn e
    cases e with
    | raw a | bound a _ _ => exact s hn a
  intro n σ y d hn e
  cases e with
  | raw a | bound a _ _ => exact w hn a

theorem locals_ext (a : LocalsOK h c R base s) (hi : i+1 ≤ h) :
    LocalsOK h (More c i) (Extend R p i) base (enter (base-i) p s) := by
  intro x j hj use
  by_cases mem : x ∈ names p
  · have paid : Paid h (More c i) j (fun _ y => castBound i j y.2) := by
      have t : Paid h (More c i) i (fun _ x => x.2) := .var .arg
      by_cases e : i = j
      · subst j; simpa [castBound] using t
      simp only [castBound,dif_neg e]
      exact (t.q (by omega)).up hj
    refine ⟨_,paid,?_⟩
    intro n σ y d hn e
    cases e with
    | raw r =>
      simp only [replace,hide,if_pos mem,Option.getD_none]
      constructor
      · by_cases u : i = j
        · subst j; simp [sz,castBound]
        simp [sz,castBound,u]
      · simp only [Parts]
        intro _ _ t;cases t
    | bound r v m =>
      obtain ⟨w,b,z⟩ := matched mem use v m
      simp only [replace,extendD,combineD,hide,if_pos mem,Option.none_or,b,Option.getD_some]
      exact val_ready z
  · rw [unused _ _ _ mem] at use
    obtain ⟨f,t,u⟩ := a x j hj use
    refine ⟨_,t.wk i,?_⟩
    intro n σ y d hn e
    cases e with
    | raw r =>
      simp only [replace,hide,if_neg mem]
      exact u hn r
    | @bound _ _ _ d _ v bs r _ m =>
      have eq : dict bs x = none := by
        cases h : dict bs x with
        | none => rfl
        | some v => exact (mem ((binding m nilEnv).1 ▸ dict_mem.mpr ⟨v,h⟩)).elim
      simp only [replace,extendD,combineD,hide,if_neg mem,eq,Option.or_none]
      exact u hn r

/-- The syntax of an array tail is fixed. There is no operation for
    appending an expression to the end of a spine. -/
def Spine : E → Prop
  | .nil | .lam .. => True
  | .cell _ _ y => Spine y
  | _ => False

def Regular : E → Prop
  | .cell k x y => (k = none → Spine y) ∧ Regular x ∧ Regular y
  | .lam _ x | .obj x => Regular x
  | .ap x y => Regular x ∧ Regular y
  | .ref .. => False
  | _ => True

def pad : E → Nat
  | .cell k x y => ar (.cell k x y) + pad x + pad y
  | .lam _ x | .obj x => pad x
  | .ap x y => pad x + pad y
  | _ => 0

theorem spine_eval {cap y σ d v w} (s : Spine y)
    (t : Counted cap eval (replace d (link σ y)) v w) : ar v = ar y := by
  induction y generalizing v w <;> try contradiction
  case nil => simp only [link,replace] at t;cases t;rfl
  case lam => simp only [link,replace] at t;cases t;rfl
  case cell k x y _ ih =>
    simp only [link,replace] at t
    cases t with
    | cell _ h =>
      cases k <;> simp only [ar]
      rw [ih s h]

theorem band_root (ok : ∀ x, (δ x).1 ≤ 0 ∧ 0 ≤ (δ x).2) (e : E) :
    (band δ e).1 ≤ 0 ∧ 0 ≤ (band δ e).2 := by
  induction e <;> simp [band,down,LevelSpan.combine,ok, *] <;> omega

theorem lam_ready {f : D (i+1)} {p b}
    (size : sz b ≤ read i (f (K i 1)))
    (step : ∀ {v bs} (a : D i), V h i a v → bindArgs p v = some bs →
      Ready h i (f a) (replace (dict bs) b)) :
    Ready h (i+1) (fun a => bump i (f a) (read i (f (K i 1)) + 1)) (.lam p b) := by
  apply val_ready
  refine ⟨?_,trivial,.lam,?_⟩
  · simp only [sz,read,bump_num]; omega
  rw [Info,Walk]
  intro v r w a va t
  cases t with
  | beta m l =>
    obtain ⟨u,z⟩ := parts_root (step a va m).2 l
    exact ⟨grow u (raise ..),by rw [bump_num];omega⟩
end Hierarchy
