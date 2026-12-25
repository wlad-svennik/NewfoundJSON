import Beta
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
@[simp] theorem unpack_fields (xs : Fields) : unpack (fields xs) = xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change (z.1,z.2) :: unpack (fields xs) = _
    rw [ih]
theorem table_inj {xs ys f g} (e : table xs f = table ys g) : xs = ys ∧ f = g := by
  have l : fields xs = fields ys → xs = ys := fun h => by simpa using congrArg unpack h
  cases f <;> cases g <;> simp [table] at * <;> simp_all
  exact Prod.ext e.1 e.2

theorem Val.objInv {xs fb} (h : Val L c t (table xs fb) m) :
    t.k = K.obj ∧ ∃ u v, m = W c t.h.length+u+v ∧ Dicts (Val L c) L c t 0 xs u ∧
      FB (Val L c) c t fb v := by
  generalize he : table xs fb = x at h
  cases h.view with
  | obj k d f => obtain ⟨rfl,rfl⟩ := table_inj he; exact ⟨k,_,_,rfl,d,f⟩
  | @array t ys =>
    cases fb with
    | none => cases ys <;> cases he
    | some => exact False.elim (arr_no he.symm)
  | _ => cases fb <;> cases he

abbrev D (L c t) := Dicts (Val L c) L c t 0
abbrev Entry (L : Layout) (c : C) (t : T) (k : String) x m :=
  (c.allowed t (L.key k) = true ∧ k.utf8ByteSize ≤ L.cap) ∧ At (Val L c) (c.kid t (L.key k)) x m
abbrev Unique (xs : Fields) := (xs.map Prod.fst).Nodup
theorem absent {xs k v} (h : findLast k xs = some v) : k ∈ xs.map Prod.fst :=
  List.mem_map.mpr ⟨_,find_mem h,rfl⟩
theorem uniq_write {xs k x} (h : Unique xs) : Unique (Bridge.write k x xs) ∧
    ∀ y, y ∈ (Bridge.write k x xs).map Prod.fst → y = k ∨ y ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [Unique,Bridge.write]
  | cons z xs ih =>
    rcases z with ⟨a,b⟩
    rw [Unique,List.map_cons,List.nodup_cons] at h
    obtain ⟨u,g⟩ := ih h.2
    rw [Bridge.write]
    split
    · rename_i eq; subst a
      exact ⟨List.nodup_cons.mpr h,fun _ hy => .inr hy⟩
    · rename_i ne
      simp only [Unique,List.map_cons,List.nodup_cons,List.mem_cons]
      exact ⟨⟨fun l => (g a l).elim ne h.1,u⟩,fun y hy => by
        rcases hy with rfl|l
        · exact .inr (.inl rfl)
        · exact (g y l).imp id Or.inr⟩

theorem update {xs k} (d : D L c t xs m) (u : Unique xs) (n : Nat) (z : E)
    (pay : match findLast k xs with
      | none => ∃ w, w ≤ n ∧ Entry L c t k z w
      | some v => ∀ l, Entry L c t k v l → ∃ w, w ≤ l+n ∧ Entry L c t k z w) :
    ∃ w, w ≤ m+n ∧ D L c t (Bridge.write k z xs) w := by
  induction xs generalizing m with
  | nil =>
    obtain ⟨_,b,h⟩ := pay
    exact ⟨_,by omega,.cons h .nil⟩
  | cons a xs ih =>
    rcases a with ⟨j,x⟩
    cases d with
    | cons g s =>
      obtain ⟨no,uq⟩ := List.nodup_cons.mp u
      rw [Bridge.write]
      rw [findLast] at pay
      split
      · rename_i e; subst j
        have hn : findLast k xs = none := by
          cases he : findLast k xs with
          | none => rfl
          | some => exact False.elim (no (absent he))
        simp only [hn,if_true,Option.or] at pay
        obtain ⟨_,l,h⟩ := pay _ g
        refine ⟨_,?_,.cons h s⟩;omega
      · rename_i e
        have eq : (findLast k xs).or (if j = k then some x else none) = findLast k xs := by
          cases findLast k xs <;> simp [Option.or,e]
        rw [eq] at pay
        obtain ⟨_,l,h⟩ := ih (s.shift 0) uq pay
        refine ⟨_,?_,.cons g (h.shift 1)⟩;omega

theorem plain {xs} (d : D L c t xs m) :
    Unique (plainDict xs) ∧ ∃ w, w ≤ m ∧ D L c t (plainDict xs) w := by
  suffices aux : ∀ ys l, D L c t ys l → Unique ys →
      let out := xs.foldl (fun acc kv => Bridge.write kv.1 kv.2 acc) ys
      Unique out ∧ ∃ w, w ≤ m+l ∧ D L c t out w by
    exact aux [] 0 .nil (by simp [Unique])
  induction xs generalizing m with
  | nil => intro ys l g u;exact ⟨u,l,by omega,g⟩
  | cons z xs ih =>
    cases d with
    | @cons i _ n _ _ g s =>
      intro ys l h u
      obtain ⟨w,b,h'⟩ := update (k:=z.1) h u n z.2 (by
        split
        · exact ⟨n,Nat.le_refl _,g⟩
        · exact fun l _ => ⟨n,by omega,g⟩)
      obtain ⟨uq,_,le,r⟩ := ih (s.shift 0) _ _ h' (uniq_write u).1
      exact ⟨uq,_,by omega,r⟩

abbrev Related (L : Layout) (c : C) (f a : T) (fn : E → E → E) :=
  ∀ k x y m n, Entry L c f k x m → Entry L c a k y n →
    ∃ w, w ≤ m+n ∧ Entry L c f k (fn x y) w
theorem move {k} (ck : Depth.mergesOK c) (hk : f.k = K.obj) (h : (f,a) ∈ c.merges)
    (g : Entry L c a k x m) : Entry L c f k x m := by
  obtain ⟨ok,t,r,v⟩ := g
  exact ⟨⟨Depth.objAllowed hk (Depth.allowed_mem ok.1),ok.2⟩,t,
    (ck _ h _ (Depth.allowed_mem ok.1)).1 _ r,v⟩

theorem scan_pay {xs ys fn} (ck : Depth.mergesOK c) (hk : f.k = K.obj) (h : (f,a) ∈ c.merges)
    (link : Related L c f a fn) (d : D L c f xs m) (g : D L c a ys n) :
    ∃ w, w ≤ m+n ∧ D L c f (scan fn xs ys) w := by
  obtain ⟨u,v,b,hv⟩ := plain d
  unfold scan
  generalize hx : plainDict xs = zs at hv u
  clear hx d
  induction ys generalizing v zs m n with
  | nil => exact ⟨_,by omega,hv⟩
  | cons z ys ih =>
    cases g with
    | @cons i _ l _ _ e r =>
      rw [List.foldl_cons]
      let value := match findLast z.1 zs with
        | some old => fn old z.2
        | none => z.2
      obtain ⟨j,le,next⟩ := update (k:=z.1) hv u l value (by
        unfold value; cases findLast z.1 zs with
        | none => exact ⟨_,Nat.le_refl _,move ck hk h e⟩
        | some w => exact fun k a => link _ _ _ k _ a e)
      obtain ⟨_,lb,v'⟩ := ih (m:=j) (r.shift 0) j (Nat.le_refl _) _ next (uniq_write u).1
      exact ⟨_,by omega,v'⟩
theorem plainInv {y} (g : Val L c t (.obj y) m) :
    t.k = K.obj ∧ ∃ n, m = W c t.h.length+n ∧ D L c t (unpack y) n := by
  generalize he : E.obj y = v at g
  cases g.view with
  | @obj t xs m fb n k h f =>
    cases fb with
    | some => cases he
    | none =>
      cases he
      cases f
      rw [unpack_fields]
      exact ⟨k,_,rfl,h⟩
  | @array t xs => cases xs <;> cases he
  | _ => cases he

theorem nested_pay (ck : Depth.mergesOK c) (hk : f.k = K.obj) (h : (f,a) ∈ c.merges)
    (n : Nat) : Related L c f a (nested n) := by
  induction n generalizing f a with
  | zero =>
    intro k x y m n _ hy
    exact ⟨n,by omega,move ck hk h hy⟩
  | succ n ih =>
    intro k x y m j hx hy
    by_cases te : ∃ x1 y1, x = .obj x1 ∧ y = .obj y1
    case neg =>
      rw [nested.eq_3 x y n (fun u v a b => te ⟨u,v,a,b⟩)]
      exact ⟨j,by omega,move ck hk h hy⟩
    obtain ⟨_,_,rfl,rfl⟩ := te; rw [nested.eq_2]
    obtain ⟨ok,s,b,v⟩ := hx
    obtain ⟨_,t,r,u⟩ := hy
    obtain ⟨ks,i,rfl,ds⟩ := plainInv v
    obtain ⟨kt,l,rfl,dt⟩ := plainInv u
    have mem := (ck _ h _ (Depth.allowed_mem ok.1)).2 s b t r ks kt
    obtain ⟨w,le,g⟩ := scan_pay ck ks mem (ih ks mem) ds dt
    exact ⟨W c s.h.length+w+0,by omega,ok,s,b,V.pack (.obj (fb:=none) ks g .nil)⟩

theorem merge_pay {xs ys i j} (ck : Depth.mergesOK c) (h : (f,a) ∈ c.merges)
    (hf : Val L c f (table xs i) m) (ha : Val L c a (table ys j) n) (z) :
    ∃ l, l ≤ m+n ∧ Val L c f (deepMerge z xs ys i j) l := by
  obtain ⟨hk,_,_,rfl,ds,fs⟩ := hf.objInv
  obtain ⟨_,_,_,rfl,dt,ft⟩ := ha.objInv
  obtain ⟨w,b,e⟩ := scan_pay ck hk h (nested_pay ck hk h z) ds dt
  cases ft with
  | nil => refine ⟨_,?_,V.pack (.obj hk e fs)⟩;omega
  | some ok v =>
    obtain ⟨t,r,u⟩ := v
    have m := Depth.allowed_mem ok
    refine ⟨_,?_,V.pack (.obj hk e (.some (Depth.objAllowed hk m) ⟨_,(ck _ h _ m).1 t r,u⟩))⟩
    omega
end Carry
