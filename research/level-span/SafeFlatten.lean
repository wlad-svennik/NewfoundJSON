/- One-layer flattening at eager global bindings.
   This is an extension of the named, counted semantics. No parser or
   engine change is assumed. The wrapper in 'source' is for the static
   checks only. There is no callable Flatten value in this semantics. -/
import Upper

namespace Hierarchy.SafeFlatten
open Bridge LevelSpan Phase

/- Moving cells out of rows discards exactly two nodes per row. -/
theorem append_sz (xs ys : List E) :
    sz (arr (xs ++ ys)) + 1 = sz (arr xs) + sz (arr ys) := by
  induction xs with
  | nil => simp [arr,sz,Nat.add_comm]
  | cons x xs ih =>
    change sz (.cell none x (arr (xs ++ ys))) + 1 =
      sz (.cell none x (arr xs)) + sz (arr ys)
    rw [sz, sz]; omega

theorem flat_sz (rs : List (List E)) :
    sz (arr (rs.map arr)) = sz (arr rs.flatten) + 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change sz (.cell none (arr r) (arr (rs.map arr))) =
      sz (arr (r ++ rs.flatten)) + 2 * (rs.length + 1)
    rw [sz,keyLen,ih,Nat.mul_succ]
    have := append_sz r rs.flatten
    omega

theorem flat_prop {P : E → Prop}
    (cell : ∀ x y, P (.cell none x y) ↔ P x ∧ P y)
    {rs : List (List E)} (ok : P (arr (rs.map arr))) : P (arr rs.flatten) := by
  have app : ∀ xs ys : List E, P (arr xs) → P (arr ys) → P (arr (xs ++ ys)) := by
    intro xs ys
    induction xs with
    | nil => exact fun _ hy => hy
    | cons x xs ih =>
      intro h hy
      obtain ⟨a,b⟩ := (cell x (arr xs)).mp h
      exact (cell x (arr (xs ++ ys))).mpr ⟨a,ih b hy⟩
  induction rs with
  | nil => exact ok
  | cons r rs ih =>
    obtain ⟨a,b⟩ := (cell (arr r) (arr (rs.map arr))).mp ok
    exact app r rs.flatten a (ih b)

variable {m i : Nat} {a : D i} {rs : List (List E)}

private theorem width_le {v : E} (h : Narrow m v) : ar v ≤ m := by
  cases v <;> try exact Nat.zero_le _
  exact h.2.2

/-- The two dimensions may be ragged. Only the maximum is needed. -/
theorem flat_length (h : Narrow m (arr (rs.map arr))) : rs.flatten.length ≤ m*m := by
  have outer := width_le h
  rw [ar_arr,List.length_map] at outer
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right m outer)
  clear outer
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have row := width_le (v:=arr r) h.1
    rw [ar_arr] at row
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih h.2.1) row

private theorem append_val {xs ys : List E} (u : V m i a (arr xs))
    (v : V m i a (arr ys)) (l : (xs ++ ys).length ≤ m)
    (s : sz (arr (xs ++ ys)) ≤ read i a) : V m i a (arr (xs ++ ys)) := by
  induction xs with
  | nil => exact v
  | cons x xs ih =>
    change (xs ++ ys).length + 1 ≤ m at l
    change sz (.cell none x (arr (xs ++ ys))) ≤ read i a at s
    have t := s
    rw [sz] at t
    refine cell_val (val_head u) (ih (val_tail u) (by omega) (by omega)) ?_ s
    change ar (arr ((x::xs) ++ ys)) ≤ m
    rw [ar_arr]
    exact l

/-- Preserve the original potential, including the behaviour of any
    functions in the rows. Only the new spine needs a length bound. -/
theorem flat_val (u : V m i a (arr (rs.map arr))) (l : rs.flatten.length ≤ m) :
    V m i a (arr rs.flatten) := by
  induction rs with
  | nil => exact u
  | cons r rs ih =>
    have s := u.size
    rw [flat_sz] at s
    rw [List.flatten_cons] at l s ⊢
    have t := l
    rw [List.length_append] at t
    exact append_val (val_head u) (ih (val_tail u) (by omega)) l (by omega)

/-- False leaves an ordinary declaration alone. True is a one-layer
    flatten with one dispatch event plus one per row and output entry. -/
inductive Post : Bool → E → E → Nat → Prop where
  | keep : Post false v v 0
  | flat (rows : List (List E)) :
      Post true (arr (rows.map arr)) (arr rows.flatten)
        (1 + rows.length + rows.flatten.length)

def next (b : Bool) (n : Nat) := if b then n*n else n

section
variable {b : Bool} {v u : E} {w : Nat}

theorem Post.facts (t : Post b v u w) (h : Narrow m v) :
    ar u ≤ next b m ∧ w ≤ sz v + 1 := by
  cases t with
  | keep => exact ⟨width_le h,Nat.zero_le _⟩
  | flat rows =>
    rw [ar_arr,flat_sz]
    have l := ar_le (arr rows.flatten)
    rw [ar_arr] at l
    exact ⟨flat_length h,by omega⟩

theorem Post.val (t : Post b v u w) (p : V m i a v) (l : ar u ≤ m) : V m i a u := by
  cases t with
  | keep => exact p
  | flat rows => rw [ar_arr] at l; exact flat_val p l

theorem Post.stable (t : Post b v u w) (p : Stable v) : Stable u := by
  cases t with
  | keep => exact p
  | flat rows => exact flat_prop (fun _ _ => Stable.cell) p

theorem Post.keys {ks} (t : Post b v u w) (p : KeyOK ks v) : KeyOK ks u := by
  cases t with
  | keep => exact p
  | flat rows => exact flat_prop (fun _ _ => by simp [KeyOK]) p


end

/-- A declaration carries a single bit recording whether its whole
    right hand side is wrapped in Flatten. No change to core E. -/
abbrev Decls := List (String × Bool × E)

def wrap (b : Bool) (e : E) := if b then E.ap (.fn "Flatten") e else e

def source : Decls → Bindings
  | [] => []
  | (x,c,e)::ds => (x,wrap c e)::source ds

/-- Every core computation uses the original counted semantics. -/
inductive Exec : Defs → Decls → E → E → Nat → Prop where
  | done : T eval (link σ e) v w → Exec σ [] e v w
  | more : T eval (link σ e) v w → Post c v u k →
      Exec (Native.save σ x u) ds t r z → Exec σ ((x,c,e)::ds) t r (w+k+z)

variable {b : Bool} {h : Nat} {db : DB} {g : Known} {δ : Cache} {e : E}

private theorem scan_wrap (s : scanDepth g blank 0 (wrap b e) = true) :
    scanDepth g blank 0 e = true := by cases b <;> exact s

private theorem reg_wrap (u : Regular (wrap b e)) : Regular e := by
  cases b
  · exact u
  · exact u.2

private theorem pad_wrap (b e) : pad (wrap b e) = pad e := by
  cases b <;> simp [wrap,pad]

private theorem labels_wrap (b e) : labels (wrap b e) = labels e := by
  cases b <;> simp [wrap,labels]

private theorem cover_wrap (u : covered h i (band δ (wrap b e))) :
    covered h i (band δ e) := by
  cases b
  · exact u
  · simp [covered,wrap,band,combine] at u
    unfold covered; omega

private theorem width_wrap : width (band δ e) ≤ width (band δ (wrap b e)) := by
  cases b
  · exact Nat.le_refl _
  · simp [width,wrap,band,combine]; omega

/-- The side condition here is local to the proof. The source semantics
    has no cap. We discharge it at each step using the previous width. -/
def saveDB (db : DB) (x : String) (c : Bool) (e : E) : DB := fun n τ =>
  ∃ σ v w u k, db n σ ∧ Limited n eval (link σ e) v w ∧ Post c v u k ∧
    ar u ≤ n ∧ τ = Native.save σ x u

theorem store (vl : valid δ) (st : Stored h db g δ)
    (sc : scanDepth g blank 0 e = true) (rg : Regular e)
    (big : ∀ {n σ}, db n σ → pad e ≤ n) (x : String) (c : Bool) :
    Stored h (saveDB db x c e) (addName g x) (update δ x (wrap c e)) := by
  have all : ∀ {n σ}, saveDB db x c e n σ → ∀ y, addName g x y = true → Stable (σ y) := by
    rintro n _ ⟨σ,v,_,u,_,r,t,p,_,rfl⟩ y hy
    by_cases eq : x = y
    · subst y
      simp only [Native.save,if_pos rfl]
      apply p.stable
      apply stable_run t.erase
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
    obtain ⟨f,p,d⟩ := root vl st sc rg big (cover_wrap hd)
    refine ⟨_,p.add (.lit (.const 1) j l),?_⟩
    rintro n _ z dict lo ⟨⟨σ,v,_,u,_,r,t,q,len,rfl⟩,_⟩
    simp only [Native.save,if_pos rfl]
    exact input_ref _ (q.val (d lo r t).1 len)
  · simp only [update,if_neg eq] at hd
    simp only [addName,if_neg eq] at hy
    obtain ⟨_,f,p,d⟩ := st.2 y j l hy hd
    refine ⟨f,p,?_⟩
    rintro n _ z dict lo ⟨⟨σ,v,_,u,_,r,_,_,_,rfl⟩,hd'⟩
    simp only [Native.save,if_neg eq]
    exact d lo ⟨r,hd'⟩

/-- For fixed source, a finite composition of identity and squaring. -/
def budget : Decls → Nat → Nat
  | [], n => n
  | (_,c,_)::ds, n => budget ds (next c n)

theorem next_poly (c) : Poly (next c) := by
  cases c
  · exact .input
  · exact .mul .input .input

theorem budget_poly (ds) : Poly (budget ds) := by
  induction ds with
  | nil => exact .input
  | cons d ds ih =>
    obtain ⟨x,c,e⟩ := d
    exact ih.sub (next_poly c)

theorem next_ge (c) (l : 2 ≤ m) : m ≤ next c m := by
  cases c
  · exact Nat.le_refl _
  · exact Nat.le_mul_of_pos_right _ (by omega : 0 < m)

private theorem pay (h a b w k z : Nat) (x : w ≤ tower h a)
    (y : k ≤ tower h a + 1) (t : z ≤ tower h b) :
    w+k+z ≤ tower h (((a+a+1)+1+1)+b+1) := by
  have one : 1 ≤ tower h 1 := by
    cases h with
    | zero => exact Nat.le_refl _
    | succ j => exact Nat.pow_pos (by decide)
  have := tower_sum h a a
  have := tower_sum h (a+a+1) 1
  have := tower_sum h (a+a+1+1+1) b
  omega

/-- Replay each prefix with every larger numerical parameter. This avoids
    both assuming monotonicity of V in its width and restarting the next
    stage with a potentially enormous intermediate tree as its input. -/
theorem program {ds t} (vl : valid δ) (st : Stored (h+1) db g δ)
    (sc : accepts g (source ds) t = true) (rg : regular (source ds) t)
    (big : ∀ {n σ}, db n σ → overhead (source ds) t ≤ n)
    (span : fast δ (source ds) t ≤ h+1) :
    ∃ p, Poly p ∧ ∀ {n σ v w ks}, 2 ≤ n → (∀ m ≥ n, db m σ) →
      (∀ y, KeyOK ks (σ y)) → programLabels (source ds) t ⊆ ks → ks.length ≤ n →
      Exec σ ds t v w →
      Narrow (budget ds n) v ∧ sz v ≤ tower h (p n) ∧ w ≤ tower h (p n) := by
  induction ds generalizing db g δ with
  | nil =>
    obtain ⟨p,pp,bnd⟩ := root_bound vl st sc rg big span
    refine ⟨p,pp,?_⟩
    intro n σ v w ks lo r d s l tr
    cases tr with
    | done u =>
      exact bnd lo (r _ (Nat.le_refl _)) (limit_trace u (key_link d (labels_ok s)) l).2
  | cons z ds ih =>
    obtain ⟨x,c,e⟩ := z
    simp only [source,accepts,Bool.and_eq_true] at sc
    rw [source,fast,Nat.max_le] at span
    rw [source,regular] at rg
    have check := scan_wrap sc.1.2
    have reg := reg_wrap rg.1
    have u : ∀ {n σ}, db n σ → pad e ≤ n := by
      intro n σ r
      have l := big r
      rw [source,overhead,pad_wrap] at l
      omega
    have valid' : valid (update δ x (wrap c e)) := by
      intro y
      unfold update
      split
      · exact band_root vl _
      · exact vl y
    have b : ∀ {n σ}, saveDB db x c e n σ → overhead (source ds) t ≤ n := by
      rintro n _ ⟨σ,_,_,_,_,r,_,_,_,_⟩
      have l := big r
      rw [source,overhead] at l
      omega
    obtain ⟨p,pp,f⟩ := root_bound vl st check reg u (Nat.le_trans width_wrap span.1)
    obtain ⟨q,pq,k⟩ := ih valid' (store vl st check reg u x c) sc.2 rg.2 b span.2
    have step := pq.sub (next_poly c)
    refine ⟨_,.add (.add (.add (.add (.add pp pp) (.const 1)) (.const 1)) (.const 1))
      (.add step (.const 1)),?_⟩
    intro n σ v w ks lo r d s l tr
    rw [source,programLabels,labels_wrap] at s
    have left := List.Subset.trans (List.subset_append_left ..) s
    have right := List.Subset.trans (List.subset_append_right ..) s
    cases tr with
    | more a post rest =>
      rename_i raw work saved fee tailWork
      have ok := key_link d (labels_ok left)
      obtain ⟨kv,lim⟩ := limit_trace a ok l
      obtain ⟨nv,sv,cost⟩ := f lo (r _ (Nat.le_refl _)) lim
      obtain ⟨len,charge⟩ := post.facts nv
      have le := next_ge c lo
      have fresh : ∀ y, KeyOK ks (Native.save σ x saved y) := by
        intro y
        unfold Native.save
        split
        · exact post.keys kv
        · exact d y
      obtain ⟨nr,sr,wr⟩ := k (Nat.le_trans lo le) (fun m hm =>
        ⟨σ,_,_,_,_,r m (Nat.le_trans le hm),
          (limit_trace a ok (Nat.le_trans l (Nat.le_trans le hm))).2,
          post,Nat.le_trans len hm,rfl⟩) fresh right (Nat.le_trans l le) rest
      have paid := pay h (p n) (q (next c n)) _ _ _ cost
        (Nat.le_trans charge (Nat.succ_le_succ sv)) wr
      refine ⟨nr,Nat.le_trans sr (tower_mono ?_ h),?_⟩
      · dsimp only; omega
      · dsimp only
        rw [← Nat.add_assoc _ (q (next c n)) 1]
        exact paid

/-- The same tower height as the original language, plus an independent
    polynomial bound for array widths. Both include arbitrary later use of
    flattened globals in the core language. -/
theorem upper {ds t} (sc : accepts known (source ds) t = true)
    (rg : regular (source ds) t) (span : fast zero (source ds) t ≤ h+1) :
    ∃ k p, Poly p ∧ ∀ {x v w}, pureJSON x = true → Exec (initial x) ds t v w →
      Narrow (budget ds (sz x + k)) v ∧
      sz v ≤ tower h (p (sz x)) ∧ w ≤ tower h (p (sz x)) := by
  obtain ⟨p,pp,f⟩ := program (δ:=zero) (by intro x; exact ⟨Int.le_refl _,Int.le_refl _⟩)
    (start_ok (overhead (source ds) t) _) sc rg (by rintro _ _ ⟨_,_,_,l,_⟩;exact l) span
  let k := overhead (source ds) t + (programLabels (source ds) t).length + 2
  refine ⟨k,_,pp.sub (.add .input (.const k)),?_⟩
  intro x v w u tr
  let ks := labels x ++ programLabels (source ds) t
  have init : ∀ y, KeyOK ks (initial x y) := by
    intro y
    unfold initial Native.save
    split
    · exact labels_ok (List.subset_append_left ..)
    · trivial
  have l : ks.length ≤ sz x + k := by
    have := labels_size x
    simp only [ks,k,List.length_append]
    omega
  exact f (n:=sz x+k) (by unfold k; omega)
    (fun m hm => ⟨x,u,by omega,by unfold k at hm; omega,rfl⟩)
    init (List.subset_append_right ..) l tr

theorem span_upper {ds t} (sc : accepts known (source ds) t = true)
    (rg : regular (source ds) t) :
    ∃ p q, Poly p ∧ Poly q ∧ ∀ {x v w}, pureJSON x = true → Exec (initial x) ds t v w →
      let H := fast zero (source ds) t
      let bound := tower (H-1) (p (sz x))
      ar v ≤ q (sz x) ∧ sz v ≤ bound ∧ w ≤ bound := by
  obtain ⟨k,p,pp,f⟩ := upper (h:=fast zero (source ds) t - 1) sc rg (by omega)
  exact ⟨p,_,pp,(budget_poly ds).sub (.add .input (.const k)),
    fun a b => ⟨width_le (f a b).1,(f a b).2⟩⟩

#print axioms flat_val
#print axioms span_upper
end Hierarchy.SafeFlatten
