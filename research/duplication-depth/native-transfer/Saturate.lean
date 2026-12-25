import FactSpace
namespace Carry.Gen

/-- A rule charges one visit per test/loop and one per proposed row,
    including old rows and rows that fail the history bound. -/
structure Batch where
  rows : DB
  ticks : Nat
  pays : rows.length ≤ ticks

def emit (f : Fact) : Batch := ⟨[f],1,Nat.le_refl _⟩
def skip : Batch := ⟨[],1,Nat.zero_le _⟩
def join (a b : Batch) : Batch :=
  ⟨a.rows ++ b.rows,1+a.ticks+b.ticks,by
    rw [List.length_append];have := a.pays; have := b.pays;omega⟩
infixr:65 " <+> " => join
def loop {α : Type} (xs : List α) (f : α → Batch) := xs.foldr (fun x a => f x <+> a) skip

theorem loop_le {α} {xs : List α} {f : α → Batch} {n b} (l : xs.length ≤ n)
    (h : ∀ x ∈ xs, (f x).ticks ≤ b) : (loop xs f).ticks ≤ 1+n*(1+b) := by
  induction xs generalizing n with
  | nil => exact Nat.le_add_right 1 _
  | cons a xs ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      have y := ih (n:=n) (by simpa using l) (fun i m => h i (.tail _ m))
      have z := h a (.head _)
      change 1+(f a).ticks+(loop xs f).ticks ≤ _
      rw [Nat.succ_mul];omega

def addFresh (m d : Nat) (xs : DB) (a : Fact) : DB :=
  if legal m d a && !(xs.contains a) then a::xs else xs

def insertAll (m d : Nat) (xs out : DB) := out.foldl (addFresh m d) xs

theorem update {m d xs} (v : Valid m d xs) (a) : Valid m d (addFresh m d xs a) ∧
    (addFresh m d xs a = xs ∨ xs.length < (addFresh m d xs a).length) := by
  unfold addFresh
  split
  · rename_i h
    simp at h
    exact ⟨⟨List.nodup_cons.mpr ⟨h.2,v.unique⟩,by
      intro f hf; rcases List.mem_cons.mp hf with rfl|k
      · exact h.1
      · exact v.all _ k⟩,.inr (by simp)⟩
  · exact ⟨v,.inl rfl⟩

theorem growth {m d xs} (v : Valid m d xs) (out) : Valid m d (insertAll m d xs out) ∧
    (insertAll m d xs out = xs ∨ xs.length < (insertAll m d xs out).length) := by
  induction out generalizing xs with
  | nil => exact ⟨v,.inl rfl⟩
  | cons a out ih =>
    obtain ⟨w,e⟩ := update v a
    change Valid m d (insertAll m d (addFresh m d xs a) out) ∧ _
    rcases e with eq|lt
    · change _ ∧ (insertAll m d (addFresh m d xs a) out = xs ∨
        xs.length < (insertAll m d (addFresh m d xs a) out).length)
      rw [eq];exact ih v
    obtain ⟨y,eq|u⟩ := ih w
    · exact ⟨y,.inr (by change xs.length < (insertAll m d (addFresh m d xs a) out).length;rw [eq];exact lt)⟩
    · exact ⟨y,.inr (Nat.lt_trans lt u)⟩

def step (m d : Nat) (rules : DB → Batch) (xs : DB) :=
  insertAll m d xs (rules xs).rows

/-- Fuel is a structural recursion device. Exhaustion returns none,
    a branch excluded below independently of the propagation rules. -/
def drive (m d : Nat) (rules : DB → Batch) : Nat → DB → Option DB × Nat
  | 0,_ => (none,0)
  | n+1,xs =>
    let batch := rules xs
    let ys := insertAll m d xs batch.rows
    let k := 1+batch.ticks
    if ys.length = xs.length then (some xs,k)
    else
      let r := drive m d rules n ys
      (r.1,k+r.2)

theorem converges {m d rules b} (bound : ∀ x, Valid m d x → (rules x : Batch).ticks ≤ b)
    (fuel : Nat) {xs} (v : Valid m d xs) (l : capacity m d < xs.length+fuel) :
    ∃ ys, (drive m d rules fuel xs).1 = some ys ∧
      Valid m d ys ∧ step m d rules ys = ys ∧ (drive m d rules fuel xs).2 ≤ fuel*(1+b) := by
  induction fuel generalizing xs with
  | zero => have := v.size;omega
  | succ n ih =>
    have cost := bound xs v
    obtain ⟨w,g⟩ := growth v (rules xs).rows
    rw [drive,Nat.succ_mul]
    dsimp only
    split
    · rename_i h
      refine ⟨xs,rfl,v,g.resolve_right (by omega),?_⟩
      simp only;omega
    · rename_i h
      have gt := g.resolve_left (fun e => h (congrArg List.length e))
      obtain ⟨ys,r,s,u,k⟩ := ih w (by omega)
      exact ⟨ys,r,s,u,by dsimp only;omega⟩

def saturate (m d : Nat) (rules : DB → Batch) :=
  drive m d rules (capacity m d+1) []

theorem saturated {m d rules b} (bound : ∀ x, Valid m d x → (rules x : Batch).ticks ≤ b) :
    ∃ ys, (saturate m d rules).1 = some ys ∧ Valid m d ys ∧ step m d rules ys = ys ∧
      (saturate m d rules).2 ≤ (capacity m d+1)*(1+b) :=
  converges bound _ ⟨by simp,by simp⟩ (by simp)

#print axioms saturated
end Carry.Gen
