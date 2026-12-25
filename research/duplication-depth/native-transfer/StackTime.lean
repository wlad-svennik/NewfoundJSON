import ScanTime
namespace Native.Text
open Bridge Carry

theorem drop_le (s : String) : (s.drop 1).utf8ByteSize ≤ s.utf8ByteSize := by
  have tail (xs i j) :
      String.utf8ByteSize.go (String.extract.go₂ xs i j) ≤ String.utf8ByteSize.go xs := by
    induction xs generalizing i with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      rw [String.extract.go₂.eq_2]
      split
      · exact Nat.zero_le _
      · simp only [String.utf8ByteSize.go];exact Nat.add_le_add_right (ih _) _
  have pre (xs i j k) :
      String.utf8ByteSize.go (String.extract.go₁ xs i j k) ≤ String.utf8ByteSize.go xs := by
    induction xs generalizing i with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      rw [String.extract.go₁.eq_2];split
      · exact tail _ _ _
      · rw [String.utf8ByteSize.go]; exact Nat.le_trans (ih _) (Nat.le_add_right _ _)
  cases s
  simp only [String.drop,Substring.drop,String.toSubstring,Substring.toString,String.extract]
  split
  · exact Nat.zero_le _
  · exact pre _ _ _ _

theorem parsed_float {s y} (h : Num.parse s = .ok y) :
    ∃ x, Num.binary x = .ok y := by
  simp only [Num.parse,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  repeat' first | contradiction | exact ⟨_,h⟩ | (cases h;exact ⟨⟨0,1,_⟩,rfl⟩) | split at h

noncomputable def atomRate (m : Nat) := 32+m+floatLimit

theorem literal_size {s x} (h : literal s = .ok x) : bytes x ≤ atomRate s.utf8ByteSize := by
  simp only [literal,bind,Except.bind,pure,Except.pure] at h
  have d := drop_le s
  have fl (q : Num.Q) (e : Num.parse s = .ok q) : (Num.render q).utf8ByteSize ≤ floatLimit := by
    obtain ⟨_,k⟩ := parsed_float e;exact floatSmall k
  repeat' first | contradiction | split at h | (cases h;done)
  all_goals
    try (rename_i q e; have z := fl q e)
    cases h
    simp only [atomRate,bytes,nodes,content,
      show "bool".utf8ByteSize = 4 from rfl,show "null".utf8ByteSize = 4 from rfl,
      show "int".utf8ByteSize = 3 from rfl,show "str".utf8ByteSize = 3 from rfl,
      show "float".utf8ByteSize = 5 from rfl] at *
    omega

-- Each pending name can contribute two expressions and two patterns
-- per enclosing loop. Track this separately from the tree already built.
def nameCost (xs : List String) := (xs.map fun x => 1 + x.utf8ByteSize).sum

theorem note_cost (ls xs ws) :
    nameCost (note ls xs ws) ≤ nameCost xs + nameCost ws := by
  induction xs generalizing ws with
  | nil => simp [note,nameCost]
  | cons x xs ih =>
    have a := ih ws
    have b := ih (ws ++ [x])
    rw [note]
    split <;> simp only [nameCost,List.map_cons,List.map_append,Duplication.sum_append,List.sum_cons,
      List.map_nil,List.sum_nil] at * <;> omega

theorem names_cost (p) : nameCost (names p) ≤ pins p + pBytes p := by
  induction p <;> simp only [names,pins,pBytes,nameCost,List.map_append,Duplication.sum_append,
    List.map_cons,List.map_nil,List.sum_nil,List.sum_cons] at * <;> omega

theorem pat_cost (xs) :
    pins (statePat xs) + pBytes (statePat xs) ≤ 1+2*nameCost xs := by
  have h (ys : List String) :
      let p := ys.foldr (fun x q => P.cons (stateVar x) q) .nil
      pins p + pBytes p ≤ 1+2*nameCost ys := by
    induction ys with
    | nil => decide
    | cons x xs ih =>
      simp only [List.foldr_cons,pins,pBytes,nameCost,List.map_cons,List.sum_cons] at *
      have : pins (stateVar x) + pBytes (stateVar x) = 1+x.utf8ByteSize := by
        unfold stateVar;split <;> rfl
      omega
  unfold statePat
  split
  · simp only [stateVar,nameCost,List.map_cons,List.sum_cons];split <;> simp only [pins,pBytes] <;> omega
  · exact h _

theorem expr_cost (xs) : bytes (stateExpr xs) ≤ 1+2*nameCost xs := by
  have h (ys : List String) :
      bytes (ys.foldr (fun x a => E.cell none (.v x) a) .nil) ≤ 1+2*nameCost ys := by
    induction ys with
    | nil => decide
    | cons x xs ih =>
      simp only [List.foldr_cons,bytes,nodes,content,keyWidth,nameCost,List.map_cons,List.sum_cons] at *
      omega
  unfold stateExpr
  split
  · simp only [bytes,nodes,content,nameCost,List.map_cons,List.sum_cons];omega
  · exact h _

def stepsSize : List (P × E) → Nat
  | [] => 0
  | (p,x)::xs => 2 + pins p + pBytes p + bytes x + stepsSize xs

theorem restore_size (xs e) : bytes (restore xs e) = bytes e + stepsSize xs := by
  induction xs generalizing e with
  | nil => rfl
  | cons p xs ih =>
    cases p
    rw [restore,ih]
    simp only [bytes,nodes,content,stepsSize]
    omega

theorem loop_size (o p x b) :
    stepsSize (closeLoop o p x b).steps ≤
      stepsSize o.steps + pins p + pBytes p + bytes x + stepsSize b.steps +
        8*nameCost b.writes + 20 := by
  have u := pat_cost b.writes
  have v := expr_cost b.writes
  have t := restore_size b.steps (stateExpr b.writes)
  simp only [closeLoop,stepsSize,loopTerm,arr,List.foldr_cons,List.foldr_nil,bytes,nodes,
    content,pins,pBytes,keyWidth,show "Fold".utf8ByteSize = 4 from rfl] at *
  omega

theorem loop_reserve (o p x b) : nameCost (closeLoop o p x b).writes ≤
    nameCost b.writes + nameCost o.writes := note_cost _ _ _

theorem add_size (b : Block) (p x u) : stepsSize (b.add p x u).steps =
    2 + pins p + pBytes p + bytes x + stepsSize b.steps := by cases u <;> rfl

theorem add_reserve (b : Block) (p x u) : nameCost (b.add p x u).writes ≤
    pins p + pBytes p + nameCost b.writes := by
  cases u
  · exact Nat.le_add_left ..
  · exact Nat.le_trans (note_cost _ _ _) (Nat.add_le_add_right (names_cost p) _)

def valSize : Val → Nat
  | .tm x => bytes x
  | .pat p => pins p + pBytes p
  | .name t => t.utf8ByteSize
  | .block b => stepsSize b.steps

def reserve : Val → Nat
  | .pat p => pins p + pBytes p
  | .block b => nameCost b.writes
  | _ => 0

def pile (s : Stack) :=
  (s.1.map valSize).sum + parsedSize s.2 .nil
def pending (s : Stack) := (s.1.map reserve).sum

set_option maxHeartbeats 6000000 in
theorem reduce_size {t op s z} (h : reduce t op s = .ok z) :
    pile z ≤ pile s + atomRate t.utf8ByteSize + 8 * pending s ∧
    pending z ≤ pending s + atomRate t.utf8ByteSize := by
  obtain ⟨vs,ds⟩ := s
  unfold reduce at h
  dsimp only at h
  simp only [Except.map] at h
  split at h
  all_goals
    repeat' first | contradiction | split at h
  all_goals
    try (rename_i v ht; have size := literal_size ht)
    cases h
    have := drop_le t
    simp only [pile,pending,List.map_cons,List.sum_cons,valSize,reserve,parsedSize,atomRate] at *
    try rw [restore_size]
    try
      rename_i update rhs pat b vs _
      have l := add_reserve b pat rhs update
      rw [add_size]
    try
      rename_i b items p outer vs _ _
      have l := loop_reserve outer p items b
      have m := loop_size outer p items b
    first
    | omega
    | (simp only [promote,bytes,nodes,content,pins,pBytes,keyWidth,stepsSize,nameCost,List.map_nil,List.sum_nil,
        show "neg".utf8ByteSize = 3 from rfl, show "str".utf8ByteSize = 3 from rfl,
        show "".utf8ByteSize = 0 from rfl] at * <;> omega)
end Native.Text
