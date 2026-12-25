import BindWork
namespace Carry.Work
open Bridge

theorem lamSize (p b) : bytes (.lam p b) = 1+space p+bytes b := by
  simp only [bytes,nodes,content,space];omega
theorem apSize (a b) : bytes (.ap a b) = 1+bytes a+bytes b := by
  simp only [bytes,nodes,content];omega
theorem tableSize (xs fb) :
    weight xs + (match fb with | none => 0 | some (p,b) => space p + bytes b) ≤
      bytes (table xs fb) := by
  cases fb with
  | none => simp only [table,objSize,rows];omega
  | some z => cases z;simp only [table,cellSize,lamSize,objSize,rows];omega

def lookupTime (xs : Fields) : E → Nat
  | .lit "str" k => probe false k xs
  | _ => 1

theorem lookup_time {M xs x} (h : weight xs + bytes x ≤ M) :
    lookupTime xs x ≤ (2+M)*M+1 := by
  unfold lookupTime
  split
  · rename_i k
    simp only [bytes,content] at h
    exact Nat.le_trans (probes false k xs) (Nat.add_le_add_right
      (Nat.mul_le_mul (by unfold len;omega : 2+len k ≤ 2+M) (by omega : weight xs ≤ M)) _)
  · omega

def projectTime (xs : Fields) (fb : Fallback) (x : E) :=
  lookupTime xs x + match keyLookup xs x,fb with
    | none,some (p,b) => (beta p b x).2
    | _,_ => 0

def applyTime (f x : E) :=
  match f with
  | .lam p b => (beta p b x).2
  | g => match Native.asTable g with
    | none => 0
    | some t => projectTime t.val.1 t.val.2 x

theorem apply_time {f x M} (h : bytes f+bytes x ≤ M) :
    applyTime f x ≤ (2+M)*M+1+betaPrice M := by
  unfold applyTime;split
  · rw [lamSize] at h
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    exact (beta_correct (by omega)).2
  split
  · exact Nat.zero_le _
  rename_i t _
  obtain ⟨⟨xs,fb⟩,he⟩ := t
  dsimp only at he ⊢
  rw [he] at h
  have q := tableSize xs fb
  unfold projectTime
  apply Nat.add_le_add (lookup_time (by omega : weight xs+bytes x ≤ M))
  split
  · dsimp only at q
    exact (beta_correct (by omega)).2
  · exact Nat.zero_le _

def mergeTime (x y : E) :=
  match Native.asTable x,Native.asTable y with
  | some a,some b =>
    (merged (depth (fields b.val.1)) a.val.1 b.val.1 a.val.2 b.val.2).2
  | _,_ => 0

theorem merge_time {x y M} (h : bytes x+bytes y ≤ M) :
    mergeTime x y ≤ price M*(M+1) := by
  unfold mergeTime;split
  · rename_i a b _ _
    have u := tableSize a.val.1 a.val.2
    have v := tableSize b.val.1 b.val.2
    rw [a.property,b.property] at h
    exact (merge_correct _ _ _ _ _ (by omega)).2
  · exact Nat.zero_le _

/-- Walk the cell spine once. Charge the forward walk, reversal, iteration
    and reconstruction even when recognition or a callback fails early.
    Callback entries already have their own events. -/
def spine : E → Nat
  | .cell _ _ xs => 1+spine xs
  | _ => 1
theorem spine_size (x) : spine x ≤ bytes x := by
  induction x with
  | cell _ _ _ _ ih => rw [spine,cellSize];omega
  | _ => simp only [spine];exact positive _

def dataTime (x : E) : Nat :=
  match x with
  | .cell none a (.cell none b .nil) =>
    8*(spine a+spine b)+mergeTime a b+(equal a b).2
  | _ => 0

def dataPrice (M : Nat) := 8*M+price M*(M+1)+(1+M+canonPrice M*M)
theorem data_time {x M} (h : bytes x ≤ M) : dataTime x ≤ dataPrice M := by
  unfold dataTime;split
  · rename_i a b
    rw [cellSize,cellSize] at h
    have t : bytes a+bytes b ≤ M := by omega
    have := spine_size a;have := spine_size b
    exact Nat.add_le_add (Nat.add_le_add (by omega) (merge_time t)) (equal_correct t).2
  · exact Nat.zero_le _

/-- A conservative schedule. For each application check every applicable
    helper, even on an entry where dispatch will occur only after evaluation. -/
def dispatchTime : E → Nat
  | .ap f x => 8*(spine f+spine x)+applyTime f x+dataTime x
  | _ => 0

def dispatchPrice (M : Nat) :=
  8*M+((2+M)*M+1+betaPrice M)+dataPrice M

theorem dispatch_time {u M} (h : bytes u ≤ M) : dispatchTime u ≤ dispatchPrice M := by
  unfold dispatchTime;split
  · rename_i f x
    rw [apSize] at h
    have := spine_size f;have := spine_size x
    exact Nat.add_le_add (Nat.add_le_add (by omega) (apply_time (by omega))) (data_time (by omega))
  · exact Nat.zero_le _
#print axioms dispatch_time
end Carry.Work
