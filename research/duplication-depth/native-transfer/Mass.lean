import Shape
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout}
theorem two {α β γ : Type} (f : α → β → γ) {x x' y y'} (a : x = x') (b : y = y') : f x y = f x' y' := by cases a; cases b; rfl
def Rigid (ρ : Local) (d : Dict) (u : Uses) :=
  ∀ x i, (x,i) ∈ u → ∀ a : Dict, a x = d x → replace a (ρ x) = ρ x
theorem Shape.rigid {ρ m e x} (s : Shape L ρ m e x) {d} (h : Rigid ρ d e.uses) :
    replace d x = x ∧ subMode d m = m := by
  induction s generalizing d with
  | var => exact ⟨h _ _ (.head _) d rfl,rfl⟩
  | atom | prim | nil | empty => exact ⟨rfl,rfl⟩
  | @lam p q i b ρ r hp nd hc hs ih =>
    refine ⟨congrArg (E.lam p) (ih (d := hide (names p) d) ?_).1,rfl⟩
    intro z j hj a eq
    by_cases hz : z ∈ names p
    · simp [shadow,hz,replace,eq,hide]
    · simp only [shadow,hz,if_false]
      exact h z j (by simp [Expr.uses,Depth.minusNames,← patNames hp,hj,hz]) a
        (by simpa [hide,hz] using eq)
  | array _ ih => exact ⟨(ih h).1,rfl⟩
  | @obj ρ fb xs vs i _ ih =>
    obtain ⟨k,l⟩ := ih h
    have eq := Mode.fields.inj l
    rw [subTable,eq]
    have hk : fields (subFields d vs) = fields vs := by rw [← subFields_eq,k]
    cases fb <;> simp [table,hk,subMode]
  | fallback _ ih =>
    have p := (ih (d:=d) (fun x j hj => h x j (List.mem_append_left _ hj))).1
    rw [replace] at p
    simp [subMode,subFb,replace,(E.lam.inj p).2]
  | neg _ ih =>
    have p := (ih (d:=d) (fun x j hj => h x j (List.mem_append_left _ hj))).1
    simp [subMode,replace,p]
  | app _ _ ia ib | bin _ _ _ ia ib | field _ _ _ ia ib | item _ _ ia ib =>
    have pa := (ia (d:=d) (fun x j hj => h x j (List.mem_append_left _ hj))).1
    have pb := ib (d:=d) (fun x j hj => h x j (List.mem_append_right _ hj))
    first
    | exact ⟨two E.ap pa pb.1,rfl⟩
    | exact ⟨two (E.cell _) pa pb.1,pb.2⟩
    | exact ⟨two (E.cell none) pa pb.1,rfl⟩
    | exact ⟨two (binary _) pa pb.1,rfl⟩

/-- A linear allocation to a sequence of entries. -/
inductive Seq (R : Nat → α → Nat → Prop) : Nat → List α → Nat → Prop where
  | nil : Seq R i [] 0
  | cons : R i x n → Seq R (i+1) xs m → Seq R i (x::xs) (n+m)

abbrev Score := T → E → Nat → Prop
def At (V : Score) (p : Port) (x : E) (n : Nat) :=
  ∃ t ∈ p, V t x n
def Wrap (L : Layout) (V : Score) (p : Port) (x : E) (n : Nat) :=
  At V p x n ∨ ∃ name v, x = E.ref name v ∧ name.utf8ByteSize ≤ L.cap ∧ At V p v n
abbrev Slots (L : Layout) (V : Score) (ρ : Local) (port : Nat → Port) (uses : Uses) (m : Nat) :=
  Seq (fun _ u => Wrap L V (port u.2) (ρ u.1)) 0 uses m
abbrev Rows (V : Score) (c : C) (t : T) :=
  Seq (fun i x n => c.allowed t i = true ∧ At V (c.kid t i) x n)
abbrev Dicts (V : Score) (L : Layout) (c : C) (t : T) :=
  Seq (fun _ (kv : String × E) n => (c.allowed t (L.key kv.1) = true ∧ kv.1.utf8ByteSize ≤ L.cap) ∧
    At V (c.kid t (L.key kv.1)) kv.2 n)
inductive FB (V : Score) (c : C) (t : T) : Fallback → Nat → Prop where
  | nil : FB V c t none 0
  | some : c.allowed t 0 = true → At V (c.kid t 0) (.lam p b) m → FB V c t (some (p,b)) m

/-- The ghost weight of a concrete value. Only the original native syntax
    is stored by the executable. No evaluator call is a premise here. -/
inductive Raw (L : Layout) (c : C) (R : Score) : Score where
  | lit : t.k = K.scalar → 0 < j → (L.light = false → k.utf8ByteSize ≤ chunk L) →
      (L.light = false → digits s ≤ chunk L*j) → Raw L c R t (.lit k s) (W c t.h.length*j)
  | prim : Builtin L op → t.k = cat op → Raw L c R t (.fn op) (W c t.h.length)
  | lam : t.k = K.lam → Patt p q → (names p).Nodup → (L.prog t.site = code q b ∧ q.size+b.size ≤ L.cap ∧ patternWidth p ≤ L.cap) →
      Shape L (shadow (names p) ρ) .tm b r →
      Slots L R ρ (c.kid t) (Depth.minusNames b.uses q) m →
      (∀ u ∈ Depth.minusNames b.uses q, c.allowed t u.2 = true) →
      Raw L c R t (.lam p r) ((1+t.w)*W c t.h.length+m)
  | array : t.k = K.arr → t.w = xs.length → t.w ≤ c.n →
      Rows R c t 0 xs m → Raw L c R t (arr xs) (W c t.h.length+m)
  | obj : t.k = K.obj → Dicts R L c t 0 xs m →
      FB R c t fb n → Raw L c R t (table xs fb) (W c t.h.length+m+n)
  | reducer : t.k = K.reducer → c.allowed t 0 = true → At R (c.kid t 0) x n →
      Raw L c R t (.ap (.fn "Fold") x) (W c t.h.length+n)
  | predicate : t.k = K.select → c.allowed t 0 = true → At R (c.kid t 0) x n →
      Raw L c R t (.ap (.fn "Filter") x) (W c t.h.length+n)
  | part : t.k = K.part → c.allowed t 0 = true → At R (c.kid t 0) x n →
      Raw L c R t (.ap (.fn "Map") x) (W c t.h.length+n)

inductive Val (L : Layout) (c : C) : Score where
  | mk {R : Score} : Raw L c R t x m → (∀ t x n, R t x n → Val L c t x n) → Val L c t x m
variable {c : C} {t : T} {x : E} {m : Nat}
theorem wpos (c t) : 0 < W c t := Nat.lt_of_lt_of_le (by omega) (Depth.Wpos c t)
theorem Val.pos (h : Val L c t x m) : 0 < m := by
  have := wpos c t.h.length
  obtain ⟨g,_⟩ := h; cases g <;> simp [Nat.add_mul] <;> first | omega | exact Nat.mul_pos this (by assumption)

theorem Seq.all {α} {R : Nat → α → Nat → Prop} {i xs m}
    (s : Seq R i xs m) {x} (hx : x ∈ xs) : ∃ j n, n ≤ m ∧ R j x n := by
  induction s with
  | nil => cases hx
  | cons h _ ih =>
    rcases List.mem_cons.mp hx with rfl|ht
    · exact ⟨_,_,Nat.le_add_right _ _,h⟩
    obtain ⟨j,n,l,k⟩ := ih ht
    exact ⟨j,n,by omega,k⟩

theorem Seq.shift {α} {R : α → Nat → Prop} {i xs m} (s : Seq (fun _ => R) i xs m) (j) :
    Seq (fun _ => R) j xs m := by
  induction s generalizing j with
  | nil => exact .nil
  | cons h _ ih => exact .cons h (ih _)

theorem Seq.transport {α} {R S : Nat → α → Nat → Prop} {i xs m}
    (s : Seq R i xs m) (k : Nat)
    (fn : ∀ j x n, x ∈ xs → n ≤ m → R j x n → ∃ b, k*b ≤ n ∧ S j x b) :
    ∃ u, k*u ≤ m ∧ Seq S i xs u := by
  induction s with
  | nil => exact ⟨0,by simp,.nil⟩
  | cons h _ ih =>
    obtain ⟨b,lb,hb⟩ := fn _ _ _ (.head _) (by omega) h
    obtain ⟨u,lu,hu⟩ := ih (fun j x n hx l => fn j x n (.tail _ hx) (by omega))
    exact ⟨_,by rw [Nat.mul_add]; exact Nat.add_le_add lb lu,.cons hb hu⟩


theorem Seq.mono {α} {R S : Nat → α → Nat → Prop} {i xs m}
    (s : Seq R i xs m) (fn : ∀ j x n, R j x n → S j x n) : Seq S i xs m := by
  induction s with
  | nil => exact .nil
  | cons h _ ih => exact .cons (fn _ _ _ h) ih

abbrev V (L : Layout) (c : C) := Raw L c (Val L c)
theorem V.pack (h : V L c t x m) : Val L c t x m := .mk h fun _ _ _ => id

theorem Val.view (h : Val L c t x m) : V L c t x m := by
  obtain ⟨a,g⟩ := h; rename_i R
  have step : ∀ {p y n}, At R p y n → At (Val L c) p y n := by
    rintro _ _ _ ⟨s,k,l⟩; exact ⟨s,k,g _ _ _ l⟩
  cases a with
  | lit k a b d => exact .lit k a b d
  | prim b k => exact .prim b k
  | reducer k h v => exact .reducer k h (step v)
  | predicate k h v => exact .predicate k h (step v)
  | part k h v => exact .part k h (step v)
  | array k eq le r => exact .array k eq le (r.mono fun _ _ _ h => ⟨h.1,step h.2⟩)
  | obj k d f =>
    refine .obj k (d.mono fun _ _ _ h => ⟨h.1,step h.2⟩) ?_
    cases f with
    | nil => exact .nil
    | some ok r => exact .some ok (step r)
  | lam k p nd a b s ok =>
    refine .lam k p nd a b (s.mono ?_) ok
    rintro j u n (r|⟨name,v,e,sz,r⟩)
    · exact .inl (step r)
    · exact .inr ⟨_,_,e,sz,step r⟩

end Carry
