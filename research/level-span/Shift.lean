/- A fixed level shift of the argument of Flatten does not repair the bound.

   Study only direct syntax <Flatten> rows. The head is at level k+1
   and rows at k+δ when the result is at k. The hypothetical reduction
   requires pure data and deletes exactly one array layer. Ordinary
   application, low binders and the level of Fold's items are unchanged.
   No changes to the interpreter or Bridge.Run are needed. -/
import ConcatBoundary

namespace Hierarchy.Shift
open Bridge Phase LevelSpan Witness

def offset (δ : Int) : E → Int
  | .fn "Flatten" => δ
  | _ => 0

/-- Bridge.scanDepth with one changed argument edge. Depth is minus level. -/
def scan (δ : Int) (s : Scope) (d : Int) : E → Bool
  | .v x => s x d
  | .g x => known x
  | .ref .. => false
  | .lit .. | .fn _ | .nil => true
  | .lam p b => decide (names p).Nodup && scan δ (enter (d+1) p s) (d+1) b
  | .obj fs => scan δ s (d+1) fs
  | .cell _ a b => scan δ s d a && scan δ s d b
  | .ap f a => scan δ s (d-1) f && scan δ s (d-offset δ f) a

/-- LevelSpan.band on the same syntax, with INPUT as the only global. -/
def bounds (δ : Int) : E → Band
  | .ref _ t => bounds δ t
  | .lam _ b | .obj b => down (bounds δ b)
  | .cell _ a b => combine 0 (bounds δ a) (bounds δ b)
  | .ap f a =>
    let u := bounds δ a
    combine 1 (bounds δ f) (u.1 + offset δ f, u.2 + offset δ f)
  | _ => (0,0)

def pattern := P.cons (.lo "a") (.cons (.lo "i") .nil)
def callback := E.lam pattern (.ap (.fn "Flatten") (arr [.v "a", .v "a"]))

/-- S(X) = <<Fold> {[a,i]: <Flatten> [a,a]}> [[0], X]. -/
def stage (items : E) :=
  E.ap (.ap (.fn "Fold") callback) (arr [arr [z], items])

def program : Nat → E
  | 0 => .g "INPUT"
  | t+1 => stage (program t)

theorem checked (δ : Int) (t : Nat) :
    scan δ blank 0 (program t) = true ∧ Regular (program t) := by
  induction t with
  | zero => exact ⟨rfl,trivial⟩
  | succ t ih =>
    simp [program, stage, callback, pattern, z, arr, scan, names, enter,
      offset, Regular, Spine, ih.1, ih.2]

def range (δ : Int) : Band := (min 0 δ, max 2 δ)

theorem levels (δ : Int) (t : Nat) :
    bounds δ (program (t+1)) = range δ := by
  have stepBounds (x : E) : bounds δ (stage x) =
      (min (min 0 δ) (bounds δ x).1, max (max 2 δ) (bounds δ x).2) := by
    have ofold : offset δ (.fn "Fold") = 0 := rfl
    have oflat : offset δ (.fn "Flatten") = δ := rfl
    have oapp (f a) : offset δ (.ap f a) = 0 := rfl
    simp only [stage, callback, z, arr, List.foldr_cons, List.foldr_nil,
      bounds, ofold, oflat, oapp, combine, down, Prod.mk.injEq]
    omega
  induction t with
  | zero =>
    rw [program, stepBounds]
    simp only [program, bounds, range, Prod.mk.injEq]
    omega
  | succ t ih =>
    rw [program, stepBounds, ih]
    simp [range]

/-- A fragment of the proposed semantics. Embed unchanged evaluations
    and allow the usual strict, cell, beta and fold rules around Flatten.
    The final rule only accepts arrays of arrays of pure JSON. -/
inductive Eval : Phase → E → E → Prop where
  | old : Run p e v → Eval p e v
  | strict : Eval eval f f' → Eval eval a a' → Eval call (.ap f' a') v →
      Eval eval (.ap f a) v
  | cell : Eval eval x x' → Eval eval xs xs' →
      Eval eval (.cell k x xs) (.cell k x' xs')
  | beta : bindArgs p a = some bs → Eval eval (replace (dict bs) b) v →
      Eval call (.ap (.lam p b) a) v
  | fold : Eval eval (foldExpr f a xs) v →
      Eval call (.ap (.ap (.fn "Fold") f) (arr [a,arr xs])) v
  | flatten (rs : List (List E)) : pureJSON (arr (rs.map arr)) = true →
      Eval call (.ap (.fn "Flatten") (arr (rs.map arr))) (arr rs.flatten)

private theorem append_pure {xs ys : List E} (x : pureJSON (arr xs) = true)
    (y : pureJSON (arr ys) = true) : pureJSON (arr (xs ++ ys)) = true := by
  induction xs with
  | nil => exact y
  | cons _ _ ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp x
    exact Bool.and_eq_true_iff.mpr ⟨h,ih t⟩

private theorem copy {a : List E} {u x : E} (r : Eval eval u (arr a))
    (pa : pureJSON (arr a) = true) (px : pureJSON x = true) :
    Eval eval (.ap callback (arr [u,x])) (arr (a ++ a)) := by
  have h := data_closed pa
  have g := data_closed px
  have matchArgs : bindArgs pattern (arr [arr a,x]) = some [("a",arr a),("i",x)] := by
    change bindArgs pattern (.cell none (arr a) (.cell none x .nil)) = _
    simp [pattern,bindArgs,h.1,g.1,pa,px]
  refine .strict (.old .lambda) (.cell r (.old (.cell g.2 .nil))) (.beta matchArgs ?_)
  change Eval eval (.ap (.fn "Flatten") (arr [arr a,arr a])) _
  refine .strict (.old .builtin) (.old (.cell h.2 (.cell h.2 .nil))) ?_
  have p : pureJSON (arr [arr a,arr a]) = true :=
    Bool.and_eq_true_iff.mpr ⟨pa,Bool.and_eq_true_iff.mpr ⟨pa,rfl⟩⟩
  simpa only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    using Eval.flatten [a,a] p

private theorem runSteps {xs a : List E} {u : E} (r : Eval eval u (arr a))
    (pa : pureJSON (arr a) = true) (p : pureJSON (arr xs) = true) :
    let ys := xs.foldl (fun b _ => b ++ b) a
    pureJSON (arr ys) = true ∧ Eval eval (foldExpr callback u xs) (arr ys) := by
  induction xs generalizing u a with
  | nil => exact ⟨pa,r⟩
  | cons _ _ ih =>
    obtain ⟨px,ps⟩ := Bool.and_eq_true_iff.mp p
    exact ih (copy r pa px) (append_pure pa pa) ps

def output : Nat → List E → List E
  | 0, xs => xs
  | t+1, xs => ConcatBoundary.doubleOver (output t xs)

theorem computes (t : Nat) (xs : List E) (p : pureJSON (arr xs) = true) :
    pureJSON (arr (output t xs)) = true ∧
    Eval eval (link (initial (arr xs)) (program t)) (arr (output t xs)) := by
  induction t with
  | zero => exact ⟨p,.old (.global (data_closed p).2)⟩
  | succ t ih =>
    have seedRun : Run eval (arr [z]) (arr [z]) := .cell .literal .nil
    obtain ⟨q,r⟩ := runSteps (.old seedRun) rfl ih.1
    exact ⟨q, .strict (.old (.strict .builtin .lambda (.partialFold rfl)))
      (.cell (.old seedRun) (.cell ih.2 (.old .nil))) (.fold r)⟩

theorem length (t : Nat) (xs : List E) :
    ar (arr (output t xs)) = tower t xs.length := by
  rw [ar_arr]
  induction t with
  | zero => rfl
  | succ t ih => rw [output,ConcatBoundary.stage_length,ih,tower]

/-- For any shift choose as many stages as the span H. This fixed
    program beats every proposed E_(H-1)(poly(input size)) bound even
    on flat inputs of zeros. Its output arity alone suffices. -/
theorem breaks_bound (δ : Int) :
    let H := width (range δ)
    ∃ t, scan δ blank 0 (program t) = true ∧ Regular (program t) ∧
      width (bounds δ (program t)) = H ∧
      (∀ xs, pureJSON (arr xs) = true →
        Eval eval (link (initial (arr xs)) (program t)) (arr (output t xs))) ∧
      ∀ p, Poly p → ∃ N, ∀ n ≥ N,
        tower (H-1) (p (sz (arr (sample n)))) < ar (arr (output t (sample n))) := by
  let H := width (range δ)
  refine ⟨H-1+1,(checked δ _).1,(checked δ _).2,by rw [levels],
    fun xs p => (computes _ xs p).2,?_⟩
  intro p pp
  obtain ⟨N,b⟩ := eventually_separates
    (pp.sub (.add (.mul .input (.const (sz z + 1))) (.const 1))) (H-1)
  refine ⟨N,fun n hn => ?_⟩
  rw [length,sample_size,sample,List.length_replicate]
  exact b n hn

#print axioms checked
#print axioms levels
#print axioms computes
#print axioms length
#print axioms breaks_bound
end Hierarchy.Shift
