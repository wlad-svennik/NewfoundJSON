import Arithmetic
import MergeShape
import KeyJoin
namespace Wire
open Bridge Native

def pairArgs : S → Option (S × S)
  | .cell none a (.cell none b .nil) => some (a,b)
  | _ => none

theorem pair_ok {s x p} (ok : pairArgs s = some p) (h : Fits s x) :
    ∃ a b, x = arr [a,b] ∧ Fits p.1 a ∧ Fits p.2 b := by
  unfold pairArgs at ok; split at ok <;> try contradiction
  cases ok
  rw [Fits] at h
  obtain ⟨a,_,rfl,ha,ht⟩ := h
  rw [Fits] at ht
  obtain ⟨b,_,rfl,hb,he⟩ := ht
  rw [Fits] at he; subst_vars
  exact ⟨a,b,rfl,ha,hb⟩

/-- Control flow and callbacks have separate symbolic rules. -/
def controlOps := ["If","And","Or","Map","Fold","Filter"]

def primitive (op : String) (s : S) : Option S :=
  if op ∈ controlOps then none
  else if op = "Keys" then some (.cap (width s))
  else if op = "neg" then some (Arith.resultShape (Arith.integer s) (Arith.places s))
  else if op = "Not" then some (.atom false (.num 5))
  else (fun p =>
    if op = "Merge" then Overlay.mergeShape 128 p.1 p.2
    else if op = "Join" then .atom false (TextBounds.joinBound p.1 p.2)
    else Arith.binaryShape op p.1 p.2) <$> pairArgs s

theorem join_args {s t x} (h : Fits s x) (ok : primitive "Join" s = some t) :
    ∃ p sep parts, pairArgs s = some p ∧ x = arr [sep,parts] ∧ Fits p.1 sep ∧
      Fits p.2 parts ∧ t = .atom false (TextBounds.joinBound p.1 p.2) := by
  change ((fun p => S.atom false (TextBounds.joinBound p.1 p.2)) <$> pairArgs s) = some t at ok
  rw [Option.map_eq_some] at ok
  obtain ⟨p,e,rfl⟩ := ok
  obtain ⟨a,b,rfl,ha,hb⟩ := pair_ok e h
  exact ⟨p,a,b,e,rfl,ha,hb,rfl⟩

/-- Join shares the scalar tag in the erased language, but only its
    dedicated rule can produce a successful named evaluation. -/
theorem no_scalar_join {a kv} : scalarEval "Join" a ≠ .ok kv := by
  intro ok
  unfold scalarEval at ok
  split at ok <;> try contradiction
  rename_i x y _ _ _
  unfold Num.calculate at ok
  simp only [Bool.not_false,ite_true,ite_false,reduceCtorEq] at ok
  split at ok <;> try contradiction
  cases hx : Num.number x <;> cases hy : Num.number y <;>
    simp [hx,hy,Num.cmp,bind,Except.bind,pure,Except.pure] at ok

theorem truth_ok (b : Bool) : Fits (.atom false (.num 5)) (Arith.lit (scalarBool b)) := by
  rw [Fits]; exact ⟨⟨_,_,rfl⟩,by simp,by cases b <;> decide⟩

theorem binary_ok {s t a b op v} (p : Fits s a) (q : Fits t b)
    (n : op ≠ "neg") (r : scalarEval op (arr [a,b]) = .ok v) :
    Fits (Arith.binaryShape op s t) (Arith.lit v) := by
  change scalarEval op (.cell none a (.cell none b .nil)) = _ at r
  unfold scalarEval at r
  split at r <;> try contradiction
  · cases r; exact truth_ok _
  · cases r; exact truth_ok _
  · rename_i e; cases e; exact Arith.calc_ok p q r

theorem scalar_ok {s t x op v} (h : Fits s x) (ok : primitive op s = some t)
    (tag : tags op = .prim) (r : scalarEval op x = .ok v) : Fits t (Arith.lit v) := by
  unfold primitive at ok
  split at ok <;> try contradiction
  split at ok
  · subst op; cases tag
  split at ok
  · subst op; cases ok; exact Arith.unary h r
  rename_i ne
  split at ok
  · subst op; cases ok
    unfold scalarEval at r
    split at r <;> try contradiction
    · cases r; exact truth_ok _
    · rename_i a b _ _ _
      have hp := Bool.and_eq_true_iff.mp h.pure
      have ha : Fits (.cap (.num (measure a))) a := by rw [Fits]; exact ⟨hp.1, Nat.le_refl _⟩
      have hb : Fits (.cap (.num (measure b))) b := by
        rw [Fits]; exact ⟨(Bool.and_eq_true_iff.mp hp.2).1,Nat.le_refl _⟩
      exact Arith.calc_ok ha hb r
  rw [Option.map_eq_some] at ok
  obtain ⟨p,pe,rfl⟩ := ok
  obtain ⟨a,b,rfl,ha,hb⟩ := pair_ok pe h
  split
  · subst op; cases tag
  split
  · subst op; exact (no_scalar_join r).elim
  · exact binary_ok ha hb ne r

theorem merge_call {s t xs ys f g} (h : Fits s (arr [table xs f,table ys g]))
    (ok : primitive "Merge" s = some t) :
    Fits t (deepMerge (depth (fields ys)) xs ys f g) := by
  change ((fun p => Overlay.mergeShape 128 p.1 p.2) <$> pairArgs s) = some t at ok
  rw [Option.map_eq_some] at ok
  obtain ⟨p,e,rfl⟩ := ok
  obtain ⟨x,y,eq,hx,hy⟩ := pair_ok e h
  simp [arr] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact Overlay.deep_ok hx hy

theorem prim_call {s t x op v} (h : Fits s x) (ok : primitive op s = some t)
    (r : Run .call (.ap (.fn op) x) v) : Fits t v := by
  generalize e : E.fn op = g at r
  cases r <;> try contradiction
  case lookup => unfold table at e; split at e <;> contradiction
  case scalar tag r => cases e; exact scalar_ok h ok tag r
  case merge => cases e; exact merge_call h ok
  case keys => cases e; cases ok; exact TextBounds.keys_fit h
  case join r =>
    cases e
    obtain ⟨_,_,_,_,rfl,a,b,rfl⟩ := join_args h ok
    exact TextBounds.join_fit a b r
  case short hop _ _ | both hop _ _ _ =>
    cases e; simp at hop; rcases hop with rfl|rfl <;> cases ok
  all_goals cases e; cases ok
end Wire
