/- Assemble bounds for all eager definitions and the result. A stored global
   carries a new estimate at each use level. INPUT is pure data at every level. -/
import Fundamental
import KeySupport
namespace Hierarchy
open Bridge LevelSpan Phase

inductive Series (cap : Nat → Prop) : Defs → Bindings → E → E → Nat → Prop where
  | done : Counted cap eval (link σ e) v w → Series cap σ [] e v w
  | more : Counted cap eval (link σ e) v w → Series cap (Native.save σ x v) ds t r z →
      Series cap σ ((x,e)::ds) t r (w+z)

abbrev Execution := Series (fun _ => True)

/-- Every eager definition preserves the same finite supply of labels. -/
theorem limit_execution {ks : List String} {m σ ds t v w}
    (d : ∀ x, KeyOK ks (σ x)) (s : programLabels ds t ⊆ ks) (l : ks.length ≤ m)
    (r : Execution σ ds t v w) : Series (fun n => n ≤ m) σ ds t v w := by
  induction r with
  | done a => exact .done (limit_trace a (key_link d (labels_ok s)) l).2
  | more a _ ih =>
    rw [programLabels] at s
    have p := List.Subset.trans (List.subset_append_left ..) s
    have q := List.Subset.trans (List.subset_append_right ..) s
    obtain ⟨u,z⟩ := limit_trace a (key_link d (labels_ok p)) l
    refine .more z (ih ?_ q)
    intro y
    unfold Native.save
    split
    · exact u
    · exact d y

theorem counted {σ ds t v} : Native.Exec σ ds t v ↔ ∃ w, Execution σ ds t v w := by
  constructor
  · intro r
    induction r with
    | done a => obtain ⟨_,h⟩ := measure a; exact ⟨_,.done h⟩
    | more a _ ih =>
      obtain ⟨_,h⟩ := measure a; obtain ⟨_,u⟩ := ih; exact ⟨_,.more h u⟩
  · rintro ⟨_,r⟩
    induction r with
    | done a => exact .done a.erase
    | more a _ ih => exact .more a.erase ih

theorem tower_sum (h x y) : tower h x + tower h y ≤ tower h (x+y+1) := by
  cases h with
  | zero => exact Nat.le_succ _
  | succ i =>
    have u := Nat.add_le_add (tower_mono (Nat.le_add_right x y) (i+1))
      (tower_mono (Nat.le_add_left y x) (i+1))
    refine Nat.le_trans u ?_
    simp only [tower,← Nat.mul_two,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (tower_strict (Nat.lt_succ_self _) i)

abbrev DB := Nat → Defs → Prop
def void : Dict := fun _ => none
def world (db : DB) : World Unit := fun n σ _ d => db n σ ∧ d = void

def Stored (h : Nat) (db : DB) (g : Known) (δ : Cache) :=
  (∀ {n σ}, db n σ → ∀ x, g x = true → Stable (σ x)) ∧
    GlobalOK h empty (world db) g δ

def push (db : DB) (x : String) (e : E) : DB := fun n τ =>
  ∃ σ v w, db n σ ∧ Limited n eval (link σ e) v w ∧ τ = Native.save σ x v

def update (δ : Cache) (x : String) (e : E) : Cache :=
  fun y => if x = y then band δ e else δ y

theorem blank_sub (e) : replace void e = e := by
  induction e <;> simp only [replace]
  case v => rfl
  case lam p b ih =>
    have : hide (names p) void = void := by funext x;simp [hide,void]
    rw [this,ih]
  all_goals simp_all

theorem input_ref {m i a v} (x) (h : V m i a v) :
    Ready m i (bump i a 1) (.ref x v) := by
  refine ⟨by rw [sz,bump_num];exact Nat.succ_le_succ h.size,?_⟩
  simp only [Parts]
  intro r w t
  cases t with
  | global g =>
    obtain ⟨rfl,l⟩ := h.value.again g
    exact ⟨grow h (raise ..),by rw [bump_num];have := h.size;omega⟩

variable {h : Nat} {db : DB} {g : Known} {δ : Cache} {e : E}

theorem root {i} (vl : valid δ) (st : Stored h db g δ)
    (sc : scanDepth g blank 0 e = true) (rg : Regular e)
    (big : ∀ {n σ}, db n σ → pad e ≤ n) (cov : covered h i (band δ e)) :
    ∃ f, Paid h empty i f ∧ ∀ {n σ v w}, 2 ≤ n → db n σ →
      Limited n eval (link σ e) v w → V n i (f n ()) v ∧ w ≤ read i (f n ()) := by
  have ok : soundWorld (world db) := by
    rintro n σ y d ⟨_,rfl⟩ k v eq;contradiction
  have t : Big (world db) e := fun _ r => big r.1
  have z : LocalsOK h empty (world db) i blank := by intro x j l u;contradiction
  obtain ⟨f,p,b⟩ := fundamental vl (by simpa using sc) rg cov ok t st.2 z
  refine ⟨f,p,?_⟩
  intro n σ v w u r tr
  have a := b (d:=void) (x:=()) (σ:=σ) u ⟨r,rfl⟩
  dsimp only at a
  rw [blank_sub] at a
  exact parts_root a.2 tr

theorem store_more (vl : valid δ) (st : Stored h db g δ)
    (sc : scanDepth g blank 0 e = true) (rg : Regular e)
    (big : ∀ {n σ}, db n σ → pad e ≤ n) (x : String) :
    Stored h (push db x e) (addName g x) (update δ x e) := by
  have all : ∀ {n σ}, push db x e n σ → ∀ y, addName g x y = true → Stable (σ y) := by
    rintro n _ ⟨σ,v,_,r,u,rfl⟩ y hy
    by_cases eq : x = y
    · subst y
      simp only [Native.save,if_pos rfl]
      apply stable_run u.erase
      intro d hd
      exact stable_link (st.1 r) sc d hd (by intros; contradiction)
    · simp only [addName,if_neg eq] at hy
      simpa only [Native.save,if_neg eq] using st.1 r y hy
  refine ⟨all,?_⟩
  intro y j l hy hd
  refine ⟨fun _ r => all r.1 y hy,?_⟩
  by_cases eq : x = y
  · subst y
    simp only [update,if_pos rfl] at hd
    obtain ⟨f,p,b⟩ := root vl st sc rg big hd
    refine ⟨_,p.add (.lit (.const 1) j l),?_⟩
    rintro n _ z d lo ⟨⟨σ,v,_,r,u,rfl⟩,_⟩
    simp only [Native.save,if_pos rfl]
    exact input_ref _ (b lo r u).1
  · simp only [update,if_neg eq] at hd
    simp only [addName,if_neg eq] at hy
    obtain ⟨_,f,p,b⟩ := st.2 y j l hy hd
    refine ⟨f,p,?_⟩
    rintro n _ z d lo ⟨⟨σ,v,_,r,u,rfl⟩,hd'⟩
    simp only [Native.save,if_neg eq]
    exact b lo ⟨r,hd'⟩

theorem root_bound (vl : valid δ) (st : Stored (h+1) db g δ)
    (sc : scanDepth g blank 0 e = true) (rg : Regular e)
    (big : ∀ {n σ}, db n σ → pad e ≤ n) (span : width (band δ e) ≤ h+1) :
    ∃ p, Poly p ∧ ∀ {n σ v w}, 2 ≤ n → db n σ → Limited n eval (link σ e) v w →
      Narrow n v ∧ sz v ≤ tower h (p n) ∧ w ≤ tower h (p n) := by
  have r := band_root vl e
  have cov : covered (h+1) (-(band δ e).1).toNat (band δ e) := by
    unfold width at span;unfold covered;omega
  obtain ⟨f,p,b⟩ := root vl st sc rg big cov
  obtain ⟨q,pq,z⟩ := p.closed (covered_top r cov)
  refine ⟨q,pq,?_⟩
  intro n σ v w l u tr
  obtain ⟨d,g⟩ := b l u tr
  exact ⟨d.narrow,Nat.le_trans d.size (z n),Nat.le_trans g (z n)⟩

def regular : Bindings → E → Prop
  | [], t => Regular t
  | (_,e)::ds,t => Regular e ∧ regular ds t

def overhead : Bindings → E → Nat
  | [], t => pad t
  | (_,e)::ds,t => pad e + overhead ds t

theorem program_bound {ds t} (vl : valid δ) (st : Stored (h+1) db g δ)
    (sc : accepts g ds t = true) (rg : regular ds t)
    (big : ∀ {n σ}, db n σ → overhead ds t ≤ n)
    (span : fast δ ds t ≤ h+1) :
    ∃ p, Poly p ∧ ∀ {n σ v w}, 2 ≤ n → db n σ → Series (fun k => k ≤ n) σ ds t v w →
      Narrow n v ∧ sz v ≤ tower h (p n) ∧ w ≤ tower h (p n) := by
  induction ds generalizing db g δ with
  | nil =>
    obtain ⟨p,a,b⟩ := root_bound vl st sc rg big span
    refine ⟨p,a,?_⟩
    intro n σ v w l u tr
    cases tr with
    | done r => exact b l u r
  | cons z ds ih =>
    obtain ⟨x,e⟩ := z
    simp only [accepts,Bool.and_eq_true] at sc
    rw [fast,Nat.max_le] at span
    rw [regular] at rg
    have u : ∀ {n σ}, db n σ → pad e ≤ n := fun r =>
      Nat.le_trans (Nat.le_add_right _ (overhead ds t)) (big r)
    have d : valid (update δ x e) := by
      intro k
      unfold update;split
      · exact band_root vl e
      · exact vl k
    have b : ∀ {n σ}, push db x e n σ → overhead ds t ≤ n := by
      rintro n _ ⟨σ,v,_,r,_,_⟩
      exact Nat.le_trans (Nat.le_add_left _ (pad e)) (big r)
    obtain ⟨p,pp,f⟩ := root_bound vl st sc.1.2 rg.1 u span.1
    obtain ⟨q,pq,k⟩ := ih d (store_more vl st sc.1.2 rg.1 u x) sc.2 rg.2 b span.2
    refine ⟨_,.add (.add pp pq) (.const 1),?_⟩
    intro n σ v w l r tr
    cases tr with
    | more a z =>
      have m := (f l r a).2.2
      obtain ⟨nv,u,g⟩ := k l ⟨_,_,_,r,a,rfl⟩ z
      have y := tower_sum h (p n) (q n)
      exact ⟨nv,by omega,Nat.le_trans (Nat.add_le_add m g) y⟩

def known := addName noNames "INPUT"
def initial (e : E) := Native.save emptyDefs "INPUT" e

def start (k : Nat) : DB := fun n σ =>
  ∃ x, pureJSON x = true ∧ sz x ≤ n ∧ k ≤ n ∧ σ = initial x

theorem ar_le (e : E) : ar e ≤ sz e := by
  induction e <;> try exact Nat.zero_le _
  case cell k x y _ ih =>
    cases k <;> simp only [ar,sz] <;> omega

theorem data_narrow {x n} (l : sz x ≤ n) : Narrow n x := by
  induction x <;> try trivial
  case cell k x y u v =>
    have := Nat.le_trans (ar_le _) l
    rw [sz] at l
    exact ⟨u (by omega),v (by omega),this⟩
  case obj i => rw [sz] at l;exact i (by omega)

theorem data_stable {x} (p : pureJSON x = true) : Stable x := by
  induction x <;> simp [pureJSON] at p
  case obj i => exact Stable.obj.mpr (i p)
  case cell i j => exact Stable.cell.mpr ⟨i p.1,j p.2⟩
  all_goals intro d _;rfl

theorem start_ok (k h) : Stored h (start k) known zero := by
  have all : ∀ {n σ}, start k n σ → ∀ x, known x = true → Stable (σ x) := by
    rintro n _ ⟨x,p,_,_,rfl⟩ y e
    simp [known,addName,noNames] at e
    subst y
    simpa [initial,Native.save] using data_stable p
  refine ⟨all,?_⟩
  intro x j l u _
  refine ⟨fun _ r => all r.1 _ u,_,(Paid.lit .input j l).add (.lit (.const 1) j l),?_⟩
  rintro n _ _ _ _ ⟨⟨v,p,z,_,rfl⟩,_⟩
  simp [known,addName,noNames] at u
  subst x
  simp only [initial,Native.save,if_pos rfl]
  exact input_ref _ (from_data p (data_narrow z) z j)

/-- The output keeps the arity bound at every rank, independently of
    the tower bound on expanded size. -/
theorem upper_narrow {ds t} (sc : accepts known ds t = true) (rg : regular ds t)
    (span : fast zero ds t ≤ h+1) :
    ∃ k p, Poly p ∧ ∀ {x v w}, pureJSON x = true → Execution (initial x) ds t v w →
      Narrow (sz x + k) v ∧ sz v ≤ tower h (p (sz x)) ∧ w ≤ tower h (p (sz x)) := by
  obtain ⟨p,a,r⟩ := program_bound (δ:=zero) (by intro x;exact ⟨Int.le_refl _,Int.le_refl _⟩)
    (start_ok (overhead ds t) _) sc rg (by rintro _ _ ⟨_,_,_,l,_⟩;exact l) span
  let k := overhead ds t + (programLabels ds t).length + 2
  refine ⟨k,_,a.sub (.add .input (.const k)),?_⟩
  intro x v w u tr
  let ks := labels x ++ programLabels ds t
  have labelsInit : ∀ y, KeyOK ks (initial x y) := by
    intro y
    unfold initial Native.save
    split
    · exact labels_ok (List.subset_append_left ..)
    · trivial
  have bound : ks.length ≤ sz x + k := by
    have := labels_size x
    simp only [ks,k,List.length_append]; omega
  exact r (n:=sz x+k) (by unfold k; omega)
    ⟨x,u,by omega,by unfold k; omega,rfl⟩
    (limit_execution labelsInit (List.subset_append_right ..) bound tr)

/-- Fixed source, arbitrary finitary data. The same polynomial bounds
    evaluation events and expanded output, including payload lengths. -/
theorem upper {ds t} (sc : accepts known ds t = true) (rg : regular ds t)
    (span : fast zero ds t ≤ h+1) :
    ∃ p, Poly p ∧ ∀ {x v w}, pureJSON x = true → Execution (initial x) ds t v w →
      sz v ≤ tower h (p (sz x)) ∧ w ≤ tower h (p (sz x)) := by
  obtain ⟨_,p,a,r⟩ := upper_narrow sc rg span
  exact ⟨p,a,fun u t => (r u t).2⟩

/-- No increase in span can output arrays of superlinear arity. -/
theorem output_arity {ds t} (sc : accepts known ds t = true) (rg : regular ds t) :
    ∃ k, ∀ {x v}, pureJSON x = true → Native.Exec (initial x) ds t v → ar v ≤ sz x + k := by
  obtain ⟨k,_,_,r⟩ := upper_narrow sc rg (Nat.le_succ (fast zero ds t))
  refine ⟨k,?_⟩
  intro x v u t
  obtain ⟨_,e⟩ := counted.mp t
  have q := (r u e).1
  cases v <;> try exact Nat.zero_le _
  exact q.2.2

theorem output_bound {ds t} (sc : accepts known ds t = true) (rg : regular ds t)
    (span : fast zero ds t ≤ h+1) :
    ∃ p, Poly p ∧ ∀ {x v}, pureJSON x = true → Native.Exec (initial x) ds t v →
      sz v ≤ tower h (p (sz x)) := by
  obtain ⟨p,a,r⟩ := upper sc rg span
  refine ⟨p,a,?_⟩
  intro x v u t
  obtain ⟨_,e⟩ := counted.mp t
  exact (r u e).1

#print axioms upper
#print axioms output_bound
end Hierarchy
