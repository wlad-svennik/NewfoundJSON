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

theorem branch_size (o c b1 b2) :
    stepsSize (closeBranch o c b1 b2).steps ≤
      stepsSize o.steps + bytes c + stepsSize b1.steps + stepsSize b2.steps +
        8*(nameCost b1.writes + nameCost b2.writes) + 20 := by
  unfold closeBranch
  dsimp only
  generalize hws : note [] b2.writes b1.writes = ws
  have w : nameCost ws ≤ nameCost b2.writes + nameCost b1.writes := hws ▸ note_cost _ _ _
  have u := pat_cost ws
  have v := expr_cost ws
  have t1 := restore_size b1.steps (stateExpr ws)
  have t2 := restore_size b2.steps (stateExpr ws)
  simp only [stepsSize,branchTerm,arr,List.foldr_cons,List.foldr_nil,bytes,nodes,
    content,pins,pBytes,keyWidth,show "If".utf8ByteSize = 2 from rfl] at *
  omega

theorem branch_reserve (o c b1 b2) : nameCost (closeBranch o c b1 b2).writes ≤
    nameCost b1.writes + nameCost b2.writes + nameCost o.writes := by
  unfold closeBranch
  dsimp only
  have w := note_cost [] b2.writes b1.writes
  have z := note_cost o.locals (note [] b2.writes b1.writes) o.writes
  omega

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

theorem atomRate_ge (m : Nat) : 32 + m ≤ atomRate m := by
  unfold atomRate; omega

theorem reduce_size {t op s z} (h : reduce t op s = .ok z) :
    pile z ≤ pile s + atomRate t.utf8ByteSize + 8 * pending s ∧
    pending z ≤ pending s + atomRate t.utf8ByteSize := by
  suffices ∀ k, (∀ v, literal t = .ok v → bytes v ≤ k) → 32 + t.utf8ByteSize ≤ k →
      pile z ≤ pile s + k + 8 * pending s ∧ pending z ≤ pending s + k from
    this _ (fun _ ht => literal_size ht) (atomRate_ge _)
  intro k hsize ha
  obtain ⟨vs,ds⟩ := s
  have hd := drop_le t
  cases op
  case store update =>
    unfold reduce at h; dsimp only at h
    split at h <;> try contradiction
    rename_i rhs pat b vs
    split at h <;> try contradiction
    cases h
    have l := add_reserve b pat rhs update
    simp only [pile,pending,List.map_cons,List.sum_cons,valSize,reserve,parsedSize,add_size] at *
    omega
  case loop =>
    unfold reduce at h; dsimp only at h
    split at h <;> try contradiction
    rename_i b items p outer vs
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    have l := loop_reserve outer p items b
    have m := loop_size outer p items b
    simp only [pile,pending,List.map_cons,List.sum_cons,valSize,reserve,parsedSize] at *
    omega
  case branch =>
    unfold reduce at h; dsimp only at h
    split at h <;> try contradiction
    rename_i b2 b1 cond outer vs
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    have l := branch_reserve outer cond b1 b2
    have m := branch_size outer cond b1 b2
    simp only [pile,pending,List.map_cons,List.sum_cons,valSize,reserve,parsedSize] at *
    omega
  case branchNoElse =>
    unfold reduce at h; dsimp only at h
    split at h <;> try contradiction
    rename_i b1 cond outer vs
    split at h <;> try contradiction
    cases h
    have l := branch_reserve outer cond b1 {}
    have m := branch_size outer cond b1 {}
    simp only [pile,pending,List.map_cons,List.sum_cons,valSize,reserve,parsedSize,
      stepsSize,nameCost,List.map_nil,List.sum_nil] at *
    omega
  case value =>
    unfold reduce at h; dsimp only [Except.map] at h
    split at h
    · cases h
      simp only [pile,pending,List.map_cons,List.sum_cons,valSize,reserve,parsedSize,
        bytes,nodes,content]
      omega
    · cases ht : literal t <;> rw [ht] at h
      · contradiction
      · rename_i v
        have size := hsize v ht
        cases h
        simp only [pile,pending,List.map_cons,List.sum_cons,valSize,reserve,parsedSize]
        omega
  all_goals
    unfold reduce at h
    dsimp only at h
    repeat' first | contradiction | split at h
  all_goals
    cases h
    simp only [pile,pending,List.map_cons,List.sum_cons,valSize,reserve,parsedSize] at *
    try rw [restore_size]
    first
    | omega
    | (simp only [promote,bytes,nodes,content,pins,pBytes,keyWidth,stepsSize,nameCost,List.map_nil,List.sum_nil,
        show "neg".utf8ByteSize = 3 from rfl, show "str".utf8ByteSize = 3 from rfl,
        show "If".utf8ByteSize = 2 from rfl, show "".utf8ByteSize = 0 from rfl] at * <;> omega)
end Native.Text
