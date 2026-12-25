import Loops
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
abbrev JFields (L : Layout) (c : C) (t : T) :=
  Seq (fun _ (z : String × E) n => (c.allowed t (L.key z.1) = true ∧ z.1.utf8ByteSize ≤ L.cap) ∧ Job L c (c.kid t (L.key z.1)) z.2 n) 0
abbrev Fout (L : Layout) (c : C) (t : T) {α : E → Prop} (v : Subtype α) (n : Nat) :=
  ∃ xs, v.val = fields xs ∧ D L c t xs n
structure Safe (L : Layout) (c : C) (B : Nat) {x : E} (r : Result x) : Prop where
  job : ∀ {m p}, m ≤ B → Job L c p x m → paid L c (rate L B) m (8*m-1) r p
  val : ∀ {m p}, m ≤ B → At (Val L c) p x m → paid L c (rate L B) m (8*m-2) r p
  fields : ∀ {m t xs}, x = Bridge.fields xs → m ≤ B → JFields L c t xs m →
     Pay L (rate L B) m (8*m+1) r (Fout L c t)

  plain : ∀ {m t xs}, x = E.obj (Bridge.fields xs) → m ≤ B → JFields L c t xs m →
     Pay L (rate L B) m (8*m+2) r (fun v n => ∃ ys, v.val = E.obj (Bridge.fields ys) ∧ D L c t ys n)
abbrev Down (L c B) {x} (go : Child x) := ∀ z h, Safe L c B (go z h)
abbrev NextOK (L c B) {f a} (go : Next f a) := ∀ z h, Safe L c B (go z h)
variable {B : Nat} {p : Port}
theorem value_pos (v : At (Val L c) p x m) : 0 < m := by
  obtain ⟨_,_,g⟩ := v; exact g.pos
theorem job_pos (v : Job L c p x m) : 0 < m := by
  cases v with
  | done g | ref _ g => exact value_pos g
  | array | obj => exact Nat.lt_of_lt_of_le (wpos _ _) (Nat.le_add_right _ _)
  | _ => omega

theorem fieldsFits {xs} (s : JFields L c t xs m) :
    nodes (fields xs) ≤ unitCost L*m+1 := by
  induction xs generalizing m with
  | nil => exact Nat.le_add_left _ _
  | cons z xs ih =>
    cases s with
    | cons g r =>
      have l := g.2.tree
      have q := ih (r.shift 0)
      simp only [spare,gap] at l
      change nodes (.cell (some _) _ (fields _)) ≤ _
      rw [nodes,Nat.mul_add];omega

theorem arrayFits {xs i} (s : Tasks L c t id i xs m) :
    nodes (arr xs) ≤ unitCost L*m+1 := by
  induction s with
  | nil => exact Nat.le_add_left _ _
  | cons g _ ih =>
    have l := g.2.tree
    simp only [spare,gap,id] at l
    change nodes (.cell none _ (arr _)) ≤ _
    rw [nodes,Nat.mul_add];omega

theorem jWidth {xs} (s : JFields L c t xs m) (le : m ≤ B) :
    L.light = false → width (fields xs) ≤ ceiling (rate L B) := by
  intro strict
  apply fieldsWidth.mpr;intro z hz
  obtain ⟨_,_,l,⟨_,small⟩,v⟩ := s.all hz
  have h := room L B;have := wide (rate L B)
  exact ⟨by omega,(v.span strict h.1 (by omega)).1⟩

theorem tasksWidth {xs} (s : Tasks L c t id 0 xs m) (le : m ≤ B) :
    L.light = false → width (arr xs) ≤ ceiling (rate L B) := by
  intro strict
  apply arrWidth.mpr;intro z hz
  obtain ⟨_,_,l,_,v⟩ := s.all hz
  have h := room L B
  exact (v.span strict h.1 (by omega)).1

theorem payFields {xs} {go : Child (fields xs)}
    (ih : Down L c B go) (le : m ≤ B) (h : JFields L c t xs m) :
    Pay L (rate L B) m (8*m+1) (Count.add [fields xs] (step _ go)) (Fout L c t) := by
  have sz : Charged L (rate L B) (fields xs) := ⟨fits (Nat.le_trans (fieldsFits h) (by omega)) le, jWidth h le⟩
  cases xs with
  | nil =>
    cases h
    exact ⟨single sz,0,by omega,by simp,[],rfl,.nil⟩
  | cons z xs =>
    cases h with
    | @cons _ _ a _ b g r =>
      obtain ⟨ok,v⟩ := g
      change Pay L _ _ _ (Count.add [fields (z::xs)] (node (.cell (some z.1) z.2 (fields xs)) go)) _
      rw [node]
      have pos := job_pos v
      apply weaken (tick (i:=8*a-1+(8*b+1)) sz _) (Nat.le_refl _) (by omega)
      apply bindPay ((ih _ .car).job (by omega) v)
      rintro ⟨y,_⟩ u _ h
      have tail := (ih _ (.cdr : Calls (.cell (some z.1) z.2 (fields xs)) (fields xs))).fields rfl (by omega : b ≤ B) (r.shift 0)
      refine over (n:=u) (post (q:=fun v n => ∃ ys, v.val = .cell (some z.1) y (fields ys) ∧ D L c t ys n) tail ?_) ?_
      · rintro ⟨v,hv⟩ n _ ⟨ys,e,l⟩
        exact ret ⟨ys,congrArg (E.cell (some z.1) y) e,l⟩
      · rintro a n _ ⟨ys,e,l⟩
        exact ⟨(z.1,y)::ys,e,.cons ⟨ok,h⟩ (l.shift 1)⟩

theorem payArray {xs} {go : Child (arr xs)} (ih : Down L c B go)
    (mem : t ∈ p) (hk : t.k = K.arr) (len : t.w = xs.length) (tw : t.w ≤ c.n)
    (le : W c t.h.length + m ≤ B) (s : Tasks L c t id 0 xs m) :
    paid L c (rate L B) (W c t.h.length + m) (8*(W c t.h.length+m)-2)
      (Count.add [arr xs] (step _ go)) p := by
  have wh := wpos c t.h.length
  have e : step (arr xs) go = plainArray xs go := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      change step (.cell none x (arr xs)) go = _
      rw [step.eq_1,show Native.asArray (.cell none x (arr xs)) = _ from recognise (x::xs)]
      rfl
  rw [e,plainArray]
  have sz : Charged L (rate L B) (arr xs) := ⟨fits (Nat.le_trans (arrayFits s) (by omega)) (by omega : m ≤ B),tasksWidth s (by omega)⟩
  apply weaken (tick (i:=8*m) sz _) (Nat.le_refl _) (by omega)
  have g := itemsPay (go:=fun x h => go x (.arrayItem h)) (f:=id)
    (fun x h _ _ l k => (ih x (.arrayItem h)).job l k) (by omega : m ≤ B) s
  refine over (n:=W c t.h.length) (post (q:=fun v n => ∃ ys, v.val = arr ys ∧ ys.length = xs.length ∧ Rows (Val L c) c t 0 ys n) g ?_) ?_
  · rintro ⟨ys,r⟩ n _ ⟨eq,h⟩
    exact ret ⟨_,rfl,eq,h⟩
  · rintro v n _ ⟨ys,eq,r,h⟩
    unfold Output;rw [eq];exact ⟨_,mem,V.pack (.array hk (len.trans r.symm) tw h)⟩

theorem payPlain {xs} {go : Child (.obj (fields xs))}
    (ih : Down L c B go) (le : m ≤ B) (h : JFields L c t xs m) :
    Pay L (rate L B) m (8*m+2) (Count.add [.obj (fields xs)] (step _ go))
      (fun v n => ∃ ys, v.val = E.obj (fields ys) ∧ D L c t ys n) := by
  change Pay L _ _ _ (Count.add [.obj (fields xs)] (node (.obj (fields xs)) go)) _
  rw [node]
  have sz : Charged L (rate L B) (.obj (fields xs)) := ⟨fits (by rw [nodes];have := fieldsFits h;omega) le, jWidth h le⟩
  refine weaken (tick sz (post ((ih _ .object).fields rfl le h) ?_)) (Nat.le_refl _) (by omega)
  rintro ⟨_,_⟩ n _ ⟨ys,rfl,g⟩
  exact ret ⟨_,rfl,g⟩

theorem lam_job {p b} (h : Job L c t' (.lam p b) m) : At (Val L c) t' (.lam p b) m := by
  generalize e : E.lam p b = x at h
  cases h with
  | done v => exact v
  | @array _ _ vs => cases vs <;> cases e
  | @obj _ _ fb => cases fb <;> cases e
  | _ => cases e

theorem fields_split {xs fb} (h : Work L c (.fields t fb) (fields xs) m) :
    ∃ a b, m = a+b ∧ JFields L c t xs a ∧ FB (Val L c) c t fb b := by
  induction xs generalizing m with
  | nil =>
    change Work _ _ _ .nil _ at h
    cases h with
    | empty => exact ⟨_,_,rfl,.nil,.nil⟩
    | fallback ok g => exact ⟨_,_,(Nat.zero_add _).symm,.nil,.some ok (lam_job g)⟩
  | cons z xs ih =>
    change Work _ _ _ (.cell (some z.1) z.2 (fields xs)) _ at h
    cases h with
    | field ok g h =>
      obtain ⟨a,b,rfl,k,l⟩ := ih h
      exact ⟨_,_,(Nat.add_assoc _ _ _).symm,.cons ⟨ok,g⟩ (k.shift 1),l⟩

theorem lam_eval {p r} {h : CallsEnd (.lam p r)} :
    recE _ h = .done [.lam p r] ⟨.lam p r,.lambda⟩ := by rw [unfoldE];rfl

theorem payObj {xs fb} {h : CallsEnd (table xs fb)} (ih : Down L c B (children _ h))
    (mem : t ∈ p) (hk : t.k = K.obj)
    (le : W c t.h.length + m + n ≤ B)
    (sz : Charged L (rate L B) (table xs fb))
    (s : JFields L c t xs m) (a : FB (Val L c) c t fb n) :
    paid L c (rate L B) (W c t.h.length + m+n) (8*(W c t.h.length+m+n)-2)
      (recE _ h) p := by
  have wh := wpos c t.h.length
  cases a with
  | nil =>
    rw [unfoldE]
    apply weaken (i:=8*m+2) _ (Nat.le_refl _) (by omega)
    refine over (n:=W c t.h.length) (payPlain ih (by omega) s) ?_
    rintro v n _ ⟨ys,eq,g⟩
    unfold Output; rw [eq]
    exact ⟨_,mem,V.pack (.obj (fb:=none) hk g .nil)⟩
  | @some pp b k ok g =>
    let go := children _ h
    have e : step _ go = node (.cell none (.obj (fields xs)) (.lam pp b)) go := by rfl
    rw [unfoldE,e,node]
    have h0 := (ih _ .car).plain rfl (by omega : m ≤ B) s
    apply weaken (i:=1+(8*m+2+1)) _ (Nat.le_refl _) (by omega)
    rw [Nat.add_right_comm]
    apply tick sz
    refine over (n:=W c t.h.length+n) (glue (b:=m) (z:=8*m+2+1)
      (q:=fun (v : {r : E // Run .eval (table xs (some (pp,b))) r}) n => ∃ ys, v.val = table ys (some (pp,b)) ∧ D L c t ys n)
      h0 (Nat.le_refl _) (by omega) ?_) ?_
    · rintro ⟨_,_⟩ n l ⟨ys,rfl,ds⟩
      refine ⟨n,1,l,by omega,?_⟩
      change Pay L _ _ _ (recE (.lam pp b) _ >>= _) _
      rw [lam_eval]
      simp only [Charged,table,nodes,width] at sz
      have small : Charged L (rate L B) (.lam pp b) := by
        simp only [Charged,nodes,width]
        refine ⟨by omega,fun strict => ?_⟩
        have := sz.2 strict;omega
      exact ⟨single small,n,Nat.le_refl _,by simp [Count.add,Count.ok,Nat.add_comm],_,rfl,ds⟩
    · rintro v n _ ⟨ys,eq,ds⟩
      unfold Output;rw [eq,Nat.add_right_comm]
      exact ⟨_,mem,V.pack (.obj hk ds (.some ok g))⟩
end Carry
