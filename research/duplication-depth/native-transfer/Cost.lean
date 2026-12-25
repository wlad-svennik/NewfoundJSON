import Span
import Clock
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {α β : Type} {K B i j : Nat} {p : α → Nat → Prop} {q : β → Nat → Prop}

def rate (L : Layout) (B : Nat) := unitCost L*(B+1)
theorem margin (L : Layout) (B : Nat) : 12*(B+1) ≤ rate L B :=
  Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
theorem fits {m : Nat} (h : nodes x ≤ unitCost L*m+10) (l : m ≤ B) : nodes x ≤ rate L B := by
  have le := Nat.mul_le_mul_left (unitCost L) l
  have a : 12 ≤ unitCost L := Nat.le_add_left _ _
  unfold rate;rw [Nat.mul_succ];omega
def Fits (K : Nat) (x : E) := nodes x ≤ K ∧ width x ≤ ceiling K
/-- In additive mode the separate trace lemma bounds the concrete width.
    The copy potential still pays for every structural node. -/
def Charged (L : Layout) (K : Nat) (x : E) :=
  nodes x ≤ K ∧ (L.light = false → width x ≤ ceiling K)
def Recorded (L : Layout) (K : Nat) (xs : List E) := ∀ x ∈ xs, Charged L K x

theorem room (L B) : L.cap ≤ rate L B ∧ B ≤ rate L B := by
  have := margin L B
  have h := Nat.le_mul_of_pos_right (unitCost L) (Nat.succ_pos B)
  change 6*L.cap+12 ≤ rate L B at h
  omega
theorem jobFits {p} (h : Job L c p x m) (l : m ≤ B) : Charged L (rate L B) x := by
  have s := h.tree;simp only [spare,gap] at s
  exact ⟨fits (by omega) l,fun strict => (h.span strict (room L B).1 (Nat.le_trans l (room L B).2)).1⟩
theorem fnFits {o} (h : String.utf8ByteSize o ≤ 6) : Charged L (rate L B) (.fn o) := by
  have := margin L B
  have := wide (rate L B)
  exact ⟨by change 1 ≤ _;omega,fun _ => by change o.utf8ByteSize ≤ _;omega⟩

def Sized (K : Nat) (xs : List E) := ∀ x ∈ xs, Fits K x
theorem join {xs ys} (a : Sized K xs) (b : Sized K ys) : Sized K (xs++ys) :=
  fun _ hx => (List.mem_append.mp hx).elim (a _) (b _)
theorem whole {xs ys} (a : Recorded L K xs) (b : Recorded L K ys) : Recorded L K (xs++ys) :=
  fun _ hx => (List.mem_append.mp hx).elim (a _) (b _)
theorem single (h : Charged L K x) : Recorded L K [x] := by simpa [Recorded] using h

def Pay (L : Layout) (K m z : Nat) (r : Count α) (p : α → Nat → Prop) : Prop :=
  match r with
  | .fail t _ => Recorded L K t ∧ t.length ≤ K*m+z
  | .done t x => Recorded L K t ∧ ∃ n, n ≤ m ∧ t.length+K*n ≤ K*m+z ∧ p x n

theorem charge {r : Count α} (h : Pay L K m i r p)
    {n j} {q : α → Nat → Prop} (a : m ≤ n)
    (b : K*m+i ≤ K*n+j) (f : ∀ x u, u ≤ m → p x u → q x u) : Pay L K n j r q := by
  cases r <;> simp only [Pay] at *
  · obtain ⟨sm,u,l,e,v⟩ := h; exact ⟨sm,_,by omega,by omega,f _ _ l v⟩
  · exact ⟨h.1, by omega⟩

theorem ret {x : α} (h : p x m) : Pay L K m i (pure x) p :=
  ⟨by simp [Recorded],m,Nat.le_refl _,by simp,h⟩
theorem ok {x : α} (h : p x m) : Pay L K m i (Count.ok x) p := ret h
theorem fail {s} : Pay L K m i (Count.error s) p := ⟨by simp [Recorded],Nat.zero_le _⟩

theorem tick {r : Count α} (sz : Charged L K x) (h : Pay L K m i r p) :
    Pay L K m (1+i) (Count.add [x] r) p := by
  cases r <;> simp only [Pay,Count.add,List.length_append,List.length_singleton] at *
  · obtain ⟨sm,u,l,e,v⟩ := h; exact ⟨whole (single sz) sm,u,l,by omega,v⟩
  · exact ⟨whole (single sz) h.1,by omega⟩

theorem glue {r : Count α} {f : α → Count β} {b z}
    (h : Pay L K m i r p) (_a : m ≤ b) (le : K*m+i ≤ K*b+z)
    (k : ∀ x u, u ≤ m → p x u →
      ∃ d j, d ≤ b ∧ K*m+i+(K*d+j) ≤ K*b+z+K*u ∧ Pay L K d j (f x) q) :
    Pay L K b z (r >>= f) q := by
  cases r with
  | fail t s => simp only [Pay,bind,Count.seq] at *; exact ⟨h.1,by omega⟩
  | done t x =>
    obtain ⟨sm,u,l,c,v⟩ := h
    obtain ⟨d,j,ld,step,g⟩ := k x u l v
    change Pay L _ _ _ (Count.add _ (f x)) _
    cases e : f x <;> rw [e] at g <;> simp only [Pay,Count.add,List.length_append] at *
    · obtain ⟨sg,w,o,a,y⟩ := g; exact ⟨whole sm sg,_,by omega,by omega,y⟩
    · exact ⟨whole sm g.1, by omega⟩

/-- The remainder of an evaluation may spend the unused portion of
    the first operand, together with a disjoint reserve. -/
theorem bindPay {r : Count α} {f : α → Count β} {b z}
    (h : Pay L K m i r p)
    (k : ∀ x u, u ≤ m → p x u → Pay L K (u+b) z (f x) q) :
    Pay L K (m+b) (i+z) (r >>= f) q := by
  apply glue h (by omega) (by rw [Nat.mul_add]; omega)
  exact fun x u l a => ⟨_,_,by omega,by simp only [Nat.mul_add];omega,k x u l a⟩

theorem mono {r : Count α} {n j} {q : α → Nat → Prop} (h : Pay L K m i r p)
    (a : m ≤ n) (b : i ≤ j) (f : ∀ x u, u ≤ m → p x u → q x u) : Pay L K n j r q :=
  charge h a (Nat.add_le_add (Nat.mul_le_mul_left _ a) b) f

theorem weaken {r : Count α} {n j} (h : Pay L K m i r p) (a : m ≤ n) (b : i ≤ j) :
    Pay L K n j r p := mono h a b (fun _ _ _ => id)

theorem post {r : Count α} {f : α → Count β} (h : Pay L K m i r p)
    (k : ∀ x u, u ≤ m → p x u → Pay L K u 0 (f x) q) : Pay L K m i (r >>= f) q :=
  bindPay (b:=0) (z:=0) h k

abbrev Output (L : Layout) (c : C) (p : Port) {α : E → Prop} (v : Subtype α) :=
  At (Val L c) p v.val
abbrev paid (L : Layout) (c : C) (K m i : Nat) {α : E → Prop}
    (r : Count (Subtype α)) (p : Port) := Pay L K m i r (Output L c p)
theorem narrow {p q : Port} {α : E → Prop} {r : Count (Subtype α)}
    (h : paid L c K m i r p) (s : C.sub p q) : paid L c K m i r q :=
  mono h (Nat.le_refl _) (Nat.le_refl _) (by rintro _ _ _ ⟨t,g,v⟩; exact ⟨t,s _ g,v⟩)

def recE (x : E) (h : CallsEnd x) := Clock.evaluate ⟨x,h⟩
def children (x : E) (h : CallsEnd x) : Child x := fun z r => recE z (h.inv r)

theorem unfoldE {x h} : recE x h = Count.add [x] (Clock.step x (children x h)) :=
  Clock.evaluate.eq_1 _

theorem op (o) (h : CallsEnd (.fn o)) : recE _ h = .done [.fn o] ⟨.fn o,.builtin⟩ := by
  rw [unfoldE];rfl

end Carry
