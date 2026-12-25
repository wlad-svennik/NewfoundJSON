import FrontCheck
set_option synthInstance.maxSize 512
namespace Depth.Fast

def dummy : (T × T) × Port := ((sc 0,sc 0),[])
def padded (m : Nat) : Evidence where
  n := 0
  d := 0
  keys := []
  res := []
  kids := []
  answers := List.replicate m dummy
  copies := []
  merges := []
  free := []
  root := [sc 0]

theorem all_lower {α} (xs : List α) (f : α → Test) :
    xs.length ≤ (each xs f).ticks := by
  have aux (ys : List α) (a : Test) :
      a.ticks + ys.length ≤ (ys.foldl (fun b x => both b (f x)) a).ticks := by
    induction ys generalizing a with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons,List.length_cons]
      apply Nat.le_trans _ (ih _)
      simp only [both];omega
  exact Nat.le_trans (Nat.le_add_left _ _) (aux xs (one true))

/-- Holding the program and depth fixed cannot bound checking time.
    Even accepted certificates may contain arbitrarily many unused rows. -/
theorem padding (m : Nat) :
    check (.atom 0 0) 0 (padded m) = true ∧
    m ≤ (verify (Expr.atom 0 0).lower 0 (padded m)).ticks := by
  constructor
  · change (verify (Expr.atom 0 0).lower 0 (padded m)).ok = true
    rw [verify_eq,Depth.verify,accept];apply decide_eq_true
    refine ⟨Nat.zero_le _,by decide,rfl,⟨?_,?_,?_⟩,?_⟩
    · simp [copiesOK,padded,Evidence.table]
    · simp [mergesOK,padded,Evidence.table]
    · intro z h
      simp only [padded,Evidence.table,List.mem_map] at h
      obtain ⟨v,k,rfl⟩ := h
      have r := (List.mem_replicate.mp k).2
      subst v;rfl
    · rw [Has,Good]
      simp [Expr.lower,Expr.skeleton,E.label,valid,sc,scalar,T.atH,padded,Evidence.table,fits]
  · let a := (padded m).table
    have h := all_lower a.calls (fun z => call (Expr.atom 0 0).lower.program (padded m) z.1 z.2)
    have l : a.calls.length = m := by simp [a,padded,Evidence.table]
    rw [l] at h
    simp only [verify,both];unfold a at h;omega
#print axioms padding
end Depth.Fast
