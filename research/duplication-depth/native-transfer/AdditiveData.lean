import Span
namespace Carry.Linear
open Bridge
variable {b n : Nat} {x y : E}

/-- The predicate is closed under substitution, including cached globals.
    Its numerical bound is on a single token, including a possible sign. -/
def OK (b : Nat) (x : E) := additive x = true ∧ width x ≤ b

theorem OK.lift (h : OK b x) (l : b ≤ n) : OK n x := ⟨h.1,Nat.le_trans h.2 l⟩
@[simp] theorem ap : OK b (.ap x y) ↔ OK b x ∧ OK b y := by
  simp [OK,additive,width,Nat.max_le,and_assoc,and_comm,and_left_comm]
@[simp] theorem cell {k} : OK b (.cell k x y) ↔ keyWidth k ≤ b ∧ OK b x ∧ OK b y := by
  simp [OK,additive,width,Nat.max_le,and_assoc,and_comm,and_left_comm]
@[simp] theorem obj : OK b (.obj x) ↔ OK b x := Iff.rfl
@[simp] theorem lam {p} : OK b (.lam p x) ↔ patternWidth p ≤ b ∧ OK b x := by
  simp [OK,additive,width,Nat.max_le,and_assoc,and_comm,and_left_comm]
@[simp] theorem ref {z} : OK b (.ref z x) ↔ z.utf8ByteSize ≤ b ∧ OK b x := by
  simp [OK,additive,width,Nat.max_le,and_assoc,and_comm,and_left_comm]
@[simp] theorem nil : OK b .nil := ⟨rfl,Nat.zero_le _⟩
@[simp] theorem op {o} : OK b (.fn o) ↔ o ≠ "*" ∧ o.utf8ByteSize ≤ b := by
  simp [OK,additive,width]
@[simp] theorem array {xs} : OK b (arr xs) ↔ ∀ z ∈ xs, OK b z := by
  induction xs with
  | nil => simp [arr]
  | cons x xs ih =>
    change OK b (.cell none x (arr xs)) ↔ _
    simp [keyWidth,ih]

theorem repl {d} (h : OK b x) (k : ∀ z v, d z = some v → OK b v) : OK b (replace d x) := by
  induction x generalizing d with
  | v z =>
    rw [replace]
    cases e : d z with
    | none => exact h
    | some v => exact k z v e
  | lam p x ih =>
    obtain ⟨l,g⟩ := lam.mp h
    refine lam.mpr ⟨l,ih g ?_⟩
    intro z v hv
    unfold hide at hv;split at hv
    · contradiction
    · exact k _ _ hv
  | ap _ _ ia ib => exact ap.mpr ⟨ia (ap.mp h).1 k,ib (ap.mp h).2 k⟩
  | cell _ _ _ ia ib =>
    obtain ⟨l,s,r⟩ := cell.mp h
    exact cell.mpr ⟨l,ia s k,ib r k⟩
  | ref _ _ ih => exact ref.mpr ⟨(ref.mp h).1,ih (ref.mp h).2 k⟩
  | obj _ ih => exact ih h k
  | _ => exact h

theorem boundArgs {p bs} (h : OK b x) (e : bindArgs p x = some bs) :
    ∀ z ∈ bs, OK b z.2 := by
  induction p generalizing x bs with
  | hi | lo =>
    rw [bindArgs] at e;split at e
    · cases e;simpa using h
    · contradiction
  | nil => cases x <;> cases e;simp
  | cons p q ia ib =>
    cases x <;> try cases e
    rename_i key a r
    cases key with
    | some => cases e
    | none =>
      obtain ⟨_,s,t⟩ := cell.mp h
      simp only [bindArgs,bind,Option.bind,pure,Option.some.injEq] at e
      cases u : bindArgs p a <;> rw [u] at e <;> try contradiction
      cases v : bindArgs q r <;> rw [v] at e <;> try contradiction
      cases e
      exact List.forall_mem_append.mpr ⟨ia s u,ib t v⟩

theorem beta {p bs} (f : OK b (.lam p x)) (a : OK b y) (eq : bindArgs p y = some bs) :
    OK b (replace (dict bs) x) := by
  apply repl (lam.mp f).2
  have k := boundArgs a eq
  clear eq
  induction bs with
  | nil => simp [dict]
  | cons z bs ih =>
    obtain ⟨name,v⟩ := z
    intro t u h
    rw [dict] at h;dsimp only at h;split at h
    · cases h;exact k _ (.head _)
    · exact ih (fun _ e => k _ (.tail _ e)) t u h

def Rows (b : Nat) (xs : Fields) := ∀ z ∈ xs, z.1.utf8ByteSize ≤ b ∧ OK b z.2
@[simp] theorem cons {z xs} : Rows b (z::xs) ↔
    (z.1.utf8ByteSize ≤ b ∧ OK b z.2) ∧ Rows b xs := by simp [Rows]
theorem rows {xs} : OK b (fields xs) ↔ Rows b xs := by
  induction xs with
  | nil => simp [Rows,fields]
  | cons z xs ih =>
    change OK b (.cell (some z.1) z.2 (fields xs)) ↔ _
    simp [ih,keyWidth,and_assoc]
def FB (b : Nat) (f : Fallback) := ∀ p t, f = some (p,t) → OK b (.lam p t)
theorem tab {xs f} : OK b (table xs f) ↔ Rows b xs ∧ FB b f := by
  rcases f with _ | ⟨p,t⟩ <;> simp [FB,table,rows,keyWidth]

theorem unpacked (h : OK b x) : Rows b (unpack x) := by
  induction x with
  | cell k _ _ _ ih =>
    cases k with
    | none => simp [Rows,unpack]
    | some =>
      obtain ⟨l,s,t⟩ := cell.mp h
      exact cons.mpr ⟨⟨l,s⟩,ih t⟩
  | _ => simp [Rows,unpack]

theorem written {k xs} (hk : String.utf8ByteSize k ≤ b) (v : OK b x) (hx : Rows b xs) :
    Rows b (write k x xs) := by
  induction xs with
  | nil => simpa [write,Rows] using And.intro hk v
  | cons z xs ih =>
    obtain ⟨p,q⟩ := cons.mp hx
    rw [write];split
    · exact cons.mpr ⟨⟨hk,v⟩,q⟩
    · exact cons.mpr ⟨p,ih q⟩

theorem plain {xs} (h : Rows b xs) : Rows b (plainDict xs) := by
  suffices ∀ ys, Rows b ys → Rows b (xs.foldl (fun acc kv => write kv.1 kv.2 acc) ys) from
    this [] (by simp [Rows])
  induction xs with
  | nil => exact fun _ => id
  | cons z xs ih =>
    obtain ⟨⟨l,v⟩,r⟩ := cons.mp h
    exact fun _ u => ih r _ (written l v u)

theorem scanned {xs ys f} (s : Rows b xs) (t : Rows b ys)
    (k : ∀ x y, OK b x → OK b y → OK b (f x y)) : Rows b (scan f xs ys) := by
  unfold scan
  have a := plain s
  generalize plainDict xs = zs at *
  induction ys generalizing zs with
  | nil => exact a
  | cons z ys ih =>
    obtain ⟨⟨l,v⟩,r⟩ := cons.mp t
    rw [List.foldl_cons]
    apply ih r
    apply written l _ a
    split
    · rename_i e; exact k _ _ (a _ (find_mem e)).2 v
    · exact v

theorem nestedOK (n) (x y) (s : OK b x) (t : OK b y) : OK b (nested n x y) := by
  induction n generalizing x y with
  | zero => exact t
  | succ n ih =>
    rw [nested.eq_def];split
    · contradiction
    · rename_i k x y h
      have : n = k := by omega
      subst k
      exact obj.mpr <| rows.mpr (scanned (unpacked (obj.mp s)) (unpacked (obj.mp t)) ih)
    · exact t

theorem merged {xs ys f g} (s : OK b (table xs f)) (t : OK b (table ys g)) (n) :
    OK b (deepMerge n xs ys f g) := by
  obtain ⟨a,h⟩ := tab.mp s
  obtain ⟨d,k⟩ := tab.mp t
  refine tab.mpr ⟨scanned a d (nestedOK n),?_⟩
  cases g with
  | none => exact h
  | some => exact k

theorem scalar {o v} (l : floatLimit+5 ≤ b) (no : o ≠ "*") (h : OK b x)
    (e : scalarEval o x = .ok v) : OK (b+2) (.lit v.1 v.2) := by
  have dig : ∀ y, OK b y → intDigits y ≤ b := by
    intro y g
    have w := g.2
    unfold intDigits
    split
    · rw [width] at w
      exact Nat.le_trans (digitLe _) (Nat.le_trans (Nat.le_max_right _ _) w)
    · omega
  have sm : Small (b+1) v := by
    apply scalarBound (by omega) _ e
    refine ⟨fun _ => by have := dig x h;omega,?_⟩
    rintro y z rfl _
    have vs := array.mp h
    exact ⟨b,b,dig _ (vs _ (.head _)),dig _ (vs _ (.tail _ (.head _))),by omega,fun e => (no e).elim⟩
  have a := sm.1
  have t := sm.2
  have := byteLe v.2
  exact ⟨rfl,by rw [width];omega⟩
end Carry.Linear
