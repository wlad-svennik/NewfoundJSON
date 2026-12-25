import FastPath

/- A rule can cross a history boundary only together with a copy obligation
   at that boundary. The obligation itself fits under the smaller cap. -/
namespace Carry.Minimum
open Gen Depth
variable {m b : Nat} {s : DB}

def Short (b : Nat) (r : Fact) :=
  r.x.h.length ≤ b ∧ r.y.h.length ≤ b ∧ r.z.h.length ≤ b

def Clear (m b : Nat) (s : DB) :=
  ∀ r ∈ s, r.rel = .copy → legal m b r → r.x.h.length < b

/-- If no legal copy requires more than b, no emitted row can exceed b
    when its site and index meet the independent size restrictions.
    A formal use number occurs as a site for lambdas and as an index
    for other fields. Both checks matter for scalar copies, whose
    histories erase individual stamps. -/
def Guard (m b : Nat) (a : Batch) :=
  Clear m b a.rows → ∀ r ∈ a.rows, r.x.site ≤ m → r.index.natAbs ≤ m → Short b r

theorem good_skip : Guard m b skip := by simp [Guard,skip]
theorem give {r} (h : Short b r) : Guard m b (emit r) := by
  simpa [Guard,emit] using (fun _ _ _ => h : Clear m b [r] → r.x.site ≤ m → r.index.natAbs ≤ m → Short b r)

theorem both {a c} (u : Guard m b a) (v : Guard m b c) : Guard m b (a <+> c) := by
  change Guard m b (Gen.join a c)
  simp only [Guard,Clear,Gen.join,List.forall_mem_append] at *
  exact fun h => ⟨u h.1,v h.2⟩

theorem each {α} {xs : List α} {f : α → Batch}
    (h : ∀ x ∈ xs, Guard m b (f x)) : Guard m b (loop xs f) := by
  induction xs with
  | nil => exact good_skip
  | cons a xs ih => exact both (h a (.head _)) (ih fun x hx => h x (.tail _ hx))

theorem lens {t : T} (h : small m b t) : t.h.length ≤ b := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

theorem tags {r : Fact} (h : legal m b r) :
    small m b r.x ∧ small m b r.y ∧ small m b r.z ∧ r.index.natAbs ≤ m := by
  simpa only [legal,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem read {p t} (v : Valid m b s) (h : t ∈ readPort s p) : small m b t := by
  obtain ⟨r,hr,eq⟩ := List.mem_filterMap.mp h
  split at eq
  · cases eq;exact (tags (v.all _ hr)).2.2.1
  · contradiction

def Sink (b : Nat) (p : Dest) := ∀ z : T, z.h.length ≤ b → Short b (p z)

theorem result_ok {h : H} (l : h.length ≤ b) (i) : Sink b (result i h) :=
  fun _ e => ⟨l,Nat.zero_le _,e⟩
theorem reply_ok {f x : T} (l : f.h.length ≤ b) (k : x.h.length ≤ b) : Sink b (reply f x) :=
  fun _ e => ⟨l,k,e⟩
theorem field_ok {f : T} (l : f.h.length ≤ b) (i) : Sink b (field f i) := by
  intro z e;unfold field;split
  · exact result_ok l i z e
  · exact ⟨l,Nat.zero_le _,e⟩
theorem send_ok {q} (v : Valid m b s) (p) (hq : Sink b q) : Guard m b (send s p q) :=
  each fun z hz => give (hq z (lens (read v hz)))
theorem invoke_ok {f x : T} {p} (v : Valid m b s)
    (l : f.h.length ≤ b) (k : x.h.length ≤ b) (hp : Sink b p) :
    Guard m b (invoke s f x p) :=
  both (give ⟨l,k,Nat.zero_le _⟩) (send_ok v _ hp)

theorem walk_ok {h : H} (v : Valid m b s) (l : h.length ≤ b) (a : E)
    {p : Dest} {t : T} (hp : Sink b p) (ht : t.h.length ≤ b) :
    Guard m b (Gen.walk s h a p t) := by
  induction a generalizing p t with
  | nil | invoke | screen => exact good_skip
  | hole i => exact send_ok v _ hp
  | pair i _ _ ia ib => exact both (ia (field_ok ht i) ht) (ib hp ht)
  | node z _ _ ih =>
    have k : (z.atH h).h.length ≤ b := by simpa using l
    rw [Gen.walk]
    refine both (give (hp _ k)) (both ?_ (ih hp k))
    split
    · exact each fun _ _ => give ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    · exact good_skip
  | app i j _ _ _ ia ib =>
    rw [Gen.walk]
    refine both (each fun f hf => each fun x hx => ?_) (both (ia (result_ok l i) ht) (ib (result_ok l j) ht))
    exact invoke_ok v (lens (read v hf)) (lens (read v hx)) hp
  | arith i j _ _ _ ia ib =>
    rw [Gen.walk]
    refine both (each fun f hf => each fun x hx => give (hp _ ?_)) (both (ia (result_ok l i) ht) (ib (result_ok l j) ht))
    simp only [numTag,scalar_len,Nat.max_le]
    exact ⟨l,lens (read v hf),lens (read v hx)⟩

theorem copy_lt {a : T} {j : Int} {rs : DB}
    (c : Clear m b rs) (u : duplicate a j ∈ rs) (v : small m b a) (l : j.natAbs ≤ m) :
    a.h.length < b :=
  c _ u rfl (by
    have e : small m b (sc 0) = true := by simp [small,sc,scalar]
    simp [legal,duplicate,v,e,l])

theorem raised {t : T} (l : t.h.length < b) (j) : (t.up j).h.length ≤ b := by
  rw [T.up_len];exact l

theorem with_copy {a : T} {j : Int} {u : Batch} (v : small m b a) (l : j.natAbs ≤ m)
    (h : a.h.length < b → Guard m b u) : Guard m b (emit (duplicate a j) <+> u) := by
  intro c
  exact both (give ⟨lens v,Nat.zero_le _,Nat.zero_le _⟩)
    (h (copy_lt c (List.mem_append_left _ (.head _)) v l)) c

theorem use_ok {f a : T} (l : f.h.length ≤ b) (v : small m b a) (many i) :
    Guard m b (dispatchUse f a many i) := by
  unfold dispatchUse
  split
  · intro c r hr x j
    rcases List.mem_cons.mp hr with e|e
    · subst r;exact ⟨lens v,Nat.zero_le _,Nat.zero_le _⟩
    have eq : r = field f i (a.up i) := List.mem_singleton.mp e
    subst r
    have t : (i:Int).natAbs ≤ m := by
      by_cases hf : f.k = K.lam
      · simp only [field,hf,if_true,result,reg] at x;exact x
      · simp only [field,hf,if_false] at j;exact j
    exact field_ok l _ _ (raised (copy_lt c (.head _) v t) _)
  · exact give (field_ok l _ _ (lens v))

theorem dist_ok {f : T} (v : Valid m b s) (l : f.h.length ≤ b) (p : Pat)
    {xs : Port} (h : ∀ x ∈ xs, small m b x) : Guard m b (Gen.distribute s f p xs) := by
  induction p generalizing xs with
  | bind is => exact each fun x hx => each fun i _ => use_ok l (h x hx) _ _
  | endp => exact good_skip
  | tuple w _ ih => exact both good_skip (ih fun x hx => h x (List.mem_filter.mp hx).1)
  | next i _ _ ia ib =>
    refine both (ia ?_) (ib h)
    intro z hz
    obtain ⟨r,hr,eq⟩ := List.mem_filterMap.mp hz
    split at eq
    · cases eq;exact (tags (v.all _ hr)).2.2.1
    · contradiction

theorem copying {t : T} {j : Int} (v : Valid m b s) (l : t.h.length < b) (k : j.natAbs ≤ m) :
    Guard m b (copyRow s t j) := by
  apply each
  intro r hr
  have a := (tags (v.all _ hr)).2.2.1
  dsimp only
  split <;> split
  all_goals first | exact good_skip | exact with_copy a k fun e => give (field_ok (raised l _) _ _ (raised e _))

theorem merging {x : T} (v : Valid m b s) (l : x.h.length ≤ b) (y) :
    Guard m b (mergeRow s x y) := by
  apply each
  intro r hr
  have a := lens (tags (v.all _ hr)).2.2.1
  split
  · refine both (give (field_ok l _ _ a)) (each fun z hz => ?_)
    split
    · exact give ⟨lens (read v hz),a,Nat.zero_le _⟩
    · exact good_skip
  · exact good_skip

theorem callbacks_ok {f a z : T} (v : Valid m b s) (out : z.h.length ≤ b) :
    Guard m b (callbacks s m f a z) := by
  refine each fun g hg => each fun i hi => ?_
  have tg := read v hg
  have act : (a.cb g i).h.length ≤ b →
      Guard m b (loop (readPort s (field a i)) fun x => invoke s (a.cb g i) x (field z i)) :=
    fun h => each fun x hx => invoke_ok v h (lens (read v hx)) (field_ok out _)
  by_cases w : 1 < a.w
  · have u : (-(i:Int)-1).natAbs ≤ m := by have := List.mem_range.mp hi;omega
    dsimp only
    rw [if_pos w]
    exact with_copy tg u fun p => act (by rw [T.cb,if_pos w];exact raised p _)
  · dsimp only
    rw [if_neg w]
    exact both good_skip (act (by rw [T.cb,if_neg w];exact lens tg))

theorem mapping {f a : T} (v : Valid m b s) (l : f.h.length ≤ b) (k : a.h.length ≤ b) :
    Guard m b (mapRow s m f a) :=
  both (give (reply_ok l k _ l)) (callbacks_ok v l)

theorem filtering {f a : T} (v : Valid m b s) (l : f.h.length ≤ b) (k : small m b a) :
    Guard m b (filterRow s m f a) := by
  refine both (each fun w _ => give (reply_ok l (lens k) _ l)) ?_
  dsimp only
  split
  · apply with_copy k (by simp)
    intro _
    exact both (callbacks_ok v l) (each fun i _ => each fun j _ => each fun r _ =>
      send_ok v _ (field_ok (f:=f.array (j+1+r)) l j))
  · exact good_skip

theorem folding {f a : T} (v : Valid m b s) (sf : small m b f) (l : a.h.length ≤ b) :
    Guard m b (foldRow s m f a) := by
  have hp := reply_ok (lens sf) l
  refine both (send_ok v _ hp) (each fun g hg => each fun t _ => ?_)
  split
  · refine each fun i hi => ?_
    have act : (t.args f 0).h.length ≤ b → (t.cb g 0).h.length ≤ b →
        Guard m b (send s (reply f a) (field (t.args f 0) 0) <+>
          send s (field t i) (field (t.args f 0) 1) <+>
          invoke s (t.cb g 0) (t.args f 0) (reply f a)) :=
      fun e d => both (send_ok v _ (field_ok e _))
        (both (send_ok v _ (field_ok e _)) (invoke_ok v d e hp))
    unfold foldTurn
    dsimp only
    split
    · rename_i w
      have u : (-1 : Int).natAbs ≤ m := by have := List.mem_range.mp hi;omega
      exact with_copy sf u fun p => with_copy (read v hg) u fun q =>
        act (by rw [T.args,T.cb,if_pos w]; exact raised p _)
            (by rw [T.cb,if_pos w]; exact raised q _)
    · rename_i w
      exact act (by rw [T.args,T.cb,if_neg w]; exact lens (t:=f) sf)
                (by rw [T.cb,if_neg w]; exact lens (read v hg))
  · exact good_skip

theorem applying {f a : T} (v : Valid m b s) (sf : small m b f) (k : small m b a)
    (P : Program) : Guard m b (applyRow P m s f a) := by
  have l := lens sf
  have u := lens k
  have hp := reply_ok l u
  unfold applyRow
  dsimp only
  cases f.k <;> try dsimp only
  case lam =>
    exact both (dist_ok v l _ (by simpa using k)) (both (walk_ok v l _ (result_ok l _) l) (send_ok v _ hp))
  case obj =>
    apply each
    intro r hr
    have e := lens (tags (v.all _ hr)).2.2.1
    split
    · split
      · exact invoke_ok v e u hp
      · exact give (hp _ e)
    · exact good_skip
  case map =>
    have z : f.part.h.length ≤ b := l
    exact both (give (hp _ z)) (give (field_ok z _ _ u))
  case fold =>
    have z : f.reducer.h.length ≤ b := l
    exact both (give (hp _ z)) (give (field_ok z _ _ u))
  case reducer => split;exact folding v sf u;exact good_skip
  case filter =>
    have z : f.select.h.length ≤ b := l
    exact both (give (hp _ z)) (give (field_ok z _ _ u))
  case select => split;exact filtering v l k;exact good_skip
  case part => split;exact mapping v l u;exact good_skip
  case cond => split;exact both (send_ok v _ hp) (send_ok v _ hp);exact good_skip
  case merge =>
    split
    · refine each fun x hx => each fun y hy => ?_
      split
      · have j := lens (read v hx)
        exact both (give ⟨j,lens (read v hy),Nat.zero_le _⟩) (give (hp _ j))
      · exact good_skip
    · exact good_skip
  case test => exact give (hp _ (by simpa using l))
  all_goals exact good_skip

theorem guarded (e : Source) (v : Valid m b s) (c : Clear m b s) :
    Guard m b (rules e m s) := by
  refine both (walk_ok v (Nat.zero_le _) _ (result_ok (Nat.zero_le _) _) (Nat.zero_le _)) (each fun r hr => ?_)
  obtain ⟨x,y,_,j⟩ := tags (v.all _ hr)
  unfold fire
  cases h : r.rel
  case copy => exact copying v (c r hr h (v.all _ hr)) j
  case merge => exact merging v (lens x) _
  case call => exact applying v x y _
  all_goals exact good_skip

#print axioms guarded
end Carry.Minimum
