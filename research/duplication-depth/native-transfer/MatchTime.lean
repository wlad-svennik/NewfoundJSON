import FrontCheck
namespace Carry.Front
open Bridge
open Depth (Expr)

/-- Traverse both children even if the first would fail. Each matching
    attempt counts its scope, pattern and code checks in the local fee.
    An array can revisit its native root, but consumes its proposal node. -/
def visits (m : Mode) (u : Expr) (x : E) : Nat :=
  match u,m,x with
  | .lam _ q b,.tm,.lam _ r => 1+q.size+visits .tm b r
  | .app _ a b,.tm,.ap y z => 1+visits .tm a y+visits .tm b z
  | .arith _ a b,.tm,.ap (.fn o) y =>
    if o = "neg" then 1+visits .tm a y
    else match y with
    | .cell none v (.cell none w .nil) => 1+visits .tm a v+visits .tm b w
    | _ => 1
  | .array _ _ a,.tm,y => 1+visits (.items 0) a y
  | .obj _ a,.tm,y =>
    match Native.asTable y with
    | some t => 1+visits (.fields t.val.2) a (fields t.val.1)
    | none => 1
  | .cell i a b,.items _,.cell none y z => 1+visits .tm a y+visits (.items (i+1)) b z
  | .cell 0 a .nil,.fields (some (p,b)),.nil => 1+visits .tm a (.lam p b)
  | .cell _ a b,.fields fb,.cell (some _) y z => 1+visits .tm a y+visits (.fields fb) b z
  | _,_,_ => 1
termination_by structural u

theorem span_pos (u) : 1 ≤ Depth.Fast.span u := by
  cases u <;> simp only [Depth.Fast.span] <;> omega

theorem visits_le (m u x) : visits m u x ≤ Depth.Fast.span u := by
  induction m,u,x using visits.induct
  all_goals rw [visits.eq_def]
  all_goals simp (config := {zetaDelta := true}) only [Depth.Fast.span, if_true, if_false, *]
  all_goals first | omega | exact span_pos _ | skip

def programVisits (ds : Bindings) (x : E) (u : Expr) : Nat :=
  match ds,u with
  | [],e => 1+visits .tm e x
  | (_,y)::rest,.app _ (.lam _ (.name _) b) arg =>
    3+visits .tm arg y+programVisits rest x b
  | _,_ => 1

theorem program_le (ds x u) : programVisits ds x u ≤ 1+Depth.Fast.span u := by
  induction ds,u using programVisits.induct with
  | case1 e => rw [programVisits];exact Nat.add_le_add_left (visits_le _ _ _) 1
  | case2 z y rest i j a b arg ih =>
    have := visits_le .tm arg y
    rw [programVisits];simp only [Depth.Fast.span,Depth.Pattern.size];omega
  | case3 ds u ne h => rw [programVisits.eq_3 _ _ _ ne h];omega

end Carry.Front
