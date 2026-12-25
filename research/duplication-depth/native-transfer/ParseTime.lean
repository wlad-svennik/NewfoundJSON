import StackTime
namespace Native.Text
open Bridge Carry

theorem weight_append (xs ys) : weight (xs++ys) = weight xs+weight ys := by
  induction xs <;> simp [weight, *,Nat.add_assoc]

theorem defs_size (ds : Bindings) (x : E) :
    parsedSize ds.reverse x + 1 = parsedSize ds .nil + bytes x := by
  have app (a b : Bindings) :
      parsedSize (a++b) x+1 = parsedSize a x+parsedSize b .nil := by
    have param (ds : Bindings) : parsedSize ds x + 1 = parsedSize ds .nil + bytes x := by
      induction ds with
      | nil => simp [parsedSize,bytes,nodes,content];omega
      | cons z ds ih => cases z;rw [parsedSize,parsedSize];omega
    induction a with
    | nil => rw [List.nil_append,parsedSize,param b,Nat.add_comm]
    | cons z a ih => cases z;rw [List.cons_append,parsedSize,parsedSize];omega
  induction ds with
  | nil => simp [parsedSize,bytes,nodes,content];omega
  | cons z ds ih =>
    cases z;rw [List.reverse_cons,app];simp only [parsedSize,show bytes .nil = 1 from rfl] at *;omega

def Fits (n : Nat) (a : Answer) :=
  ∀ ds x, a = .ok (ds,x) → parsedSize ds x ≤ n

theorem doneFits (ts s) : Fits (pile s) (done ts s) := by
  unfold done;split
  · rename_i x ds
    rintro _ _ h;cases h
    have := defs_size ds x
    simp only [pile,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,valSize]
    omega
  all_goals intros _ _ h;contradiction

-- A target spelling can appear once in every enclosing loop. The parser
-- still takes linearly many grammar moves. The expanded syntax can now
-- have quadratic size, including pattern and identifier bytes.
noncomputable def spaceLeft (gas : Nat) (s : Stack) (v : Nat) :=
  pile s + gas*atomRate 0 + v + gas*(8*(pending s + gas*atomRate 0 + v))

theorem spend {t op s z v w} (h : reduce t op s = .ok z)
    (vol : t.utf8ByteSize+w ≤ v) (n : Nat) :
    spaceLeft n z w ≤ spaceLeft (n+1) s v := by
  obtain ⟨a,b⟩ := reduce_size h
  rw [show atomRate t.utf8ByteSize = atomRate 0+t.utf8ByteSize by unfold atomRate;omega] at a b
  have l : pending z + n*atomRate 0 + w ≤ pending s + (n+1)*atomRate 0 + v := by
    rw [Nat.succ_mul];omega
  have r := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 8 l)
  unfold spaceLeft
  rw [Nat.succ_mul n (8*_)]
  rw [Nat.succ_mul n (atomRate 0)] at r ⊢
  omega

/-- No arbitrary timeout. Every token buys 25 units. Popping a task
    without reading a token strictly decreases the pending weight. -/
theorem progress (gas : Nat) (ks ts s)
    (space : 25*ts.length+weight ks < gas) :
    ∃ a b, drive gas ks ts s = some (a,b) ∧ b ≤ gas ∧
      Fits (spaceLeft gas s (volume ts)) a := by
  induction gas generalizing ks ts s with
  | zero => omega
  | succ n ih =>
    cases ks with
    | nil =>
      refine ⟨_,n,rfl,by omega,?_⟩
      intro ds x e; exact Nat.le_trans (doneFits ts s ds x e) (by unfold spaceLeft; omega)
    | cons k ks =>
      rw [weight] at space
      rw [drive]
      cases plan ts k with
      | fail msg => exact ⟨_,n,rfl,by omega,by intro _ _ t;contradiction⟩
      | expand op extra lt =>
        dsimp only
        cases eq : reduce "" op s with
        | error => exact ⟨_,n,rfl,by omega,by intro _ _ t;contradiction⟩
        | ok v =>
          have c := spend (v:=volume ts) (w:=volume ts) eq (by rw [show "".utf8ByteSize = 0 from rfl,Nat.zero_add]; exact Nat.le_refl _) n
          obtain ⟨a,b,t,l,f⟩ := ih (extra++ks) ts v (by rw [weight_append];omega)
          exact ⟨a,b,t,by omega,fun ds x e => Nat.le_trans (f ds x e) c⟩
      | shift op extra le =>
        cases ts with
        | nil => exact ⟨_,n,rfl,by omega,by intro _ _ t;contradiction⟩
        | cons t ts =>
          rw [List.length_cons] at space
          dsimp only
          cases eq : reduce t op s with
          | error => exact ⟨_,n,rfl,by omega,by intro _ _ t;contradiction⟩
          | ok v =>
            have inc : volume (t::ts) = t.utf8ByteSize+1+volume ts := rfl
            have c := spend (v:=volume (t::ts)) (w:=volume ts) eq (by omega) n
            obtain ⟨a,b,t,l,f⟩ := ih (extra++ks) ts v
              (by rw [weight_append];omega)
            exact ⟨a,b,t,by omega,fun ds x e => Nat.le_trans (f ds x e) c⟩

theorem program_ok (ts) :
    (drive (budget ts) [.top] ts ([],[])).isSome ∧ (program ts).2 ≤ budget ts ∧
    Fits (spaceLeft (budget ts) ([],[]) (volume ts)) (program ts).1 := by
  obtain ⟨a,b,t,l,f⟩ := progress (budget ts) [.top] ts ([],[])
    (by simp [budget,weight,rank])
  rw [program];simp only [t]
  exact ⟨rfl,Nat.sub_le _ _,f⟩

def moves (src : String) := match lex src with
  | .error _ => 0
  | .ok ts => (program ts).2

def limit (n : Nat) := 25*(2*n+1)+7
noncomputable def parsedLimit (n : Nat) :=
  1+limit n*atomRate 0+8*n + limit n*(8*(0+limit n*atomRate 0+8*n))

theorem parser (src : String) :
    moves src ≤ limit src.utf8ByteSize ∧ Fits (parsedLimit src.utf8ByteSize) (parse src) := by
  have z := lexer src
  unfold moves parse
  cases eq : lex src with
  | error => exact ⟨Nat.zero_le _,by intro ds x k; contradiction⟩
  | ok ts =>
    obtain ⟨r,h⟩ := z.2 ts eq
    have l : budget ts ≤ limit src.utf8ByteSize := by unfold budget limit;omega
    have t := program_ok ts
    refine ⟨Nat.le_trans t.2.1 l,fun ds x e => Nat.le_trans (t.2.2 ds x e) ?_⟩
    have inc := Nat.mul_le_mul_right (atomRate 0) l
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left inc 1) h)
      (Nat.mul_le_mul l (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left inc 0) h)))

#print axioms progress
#print axioms parser
end Native.Text
