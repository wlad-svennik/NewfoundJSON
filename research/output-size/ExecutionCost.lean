import Combinators

namespace Wire.Cost
open Bridge Native

/-- Analyse one invocation. Map describes one symbolic callback, then
    multiplies by the maximum entry count. If always pays for its guard. -/
def estimate : Nat → Model
  | 0 => fun _ => none
  | m+1 => fun a => do
    let model := estimate m
    match a with
    | .data s => return (.data s, volume s)
    | .prim _ | .lam .. => return (a, .num 1)
    | .ref t =>
      let z ← model t
      return (z.1, .plus (.num 1) z.2)
    | .obj t =>
      let z ← model t
      let u ← asData (some z.1)
      return (.data (.obj u), .plus (.num 1) z.2)
    | .cell k x y =>
      let l ← model x
      let r ← model y
      let z ← assemble k l.1 r.1
      return (z, .plus (.num 1) (.plus l.2 r.2))
    | .ap f x =>
      let u ← model f
      let v ← model x
      let z ← price model u.1 v.1
      return (z.1, .plus (.num 1) (.plus u.2 (.plus (.num 1) (.plus v.2 z.2))))
    | .branch c x y =>
      let guard ← model c
      let _ ← asData (some guard.1)
      let l ← model x
      let r ← model y
      let s ← asData (some l.1)
      let t ← asData (some r.1)
      return (.data (Fold.joinState s t), .plus (.num 3) (.plus guard.2 (.peak l.2 r.2)))
    | .logic _ x y =>
      let l ← model x
      let _ ← asData (some l.1)
      let r ← model y
      let _ ← asData (some r.1)
      return (.data (.atom false (.num 5)), .plus (.num 3) (.plus l.2 r.2))
    | .filter f x =>
      let u ← model f
      let v ← model x
      let p ← asList (some v.1)
      let z ← model (.ap u.1 (.data p.2))
      let _ ← asData (some z.1)
      return (.data (.many p.1 p.2), mapBill u.2 v.2 p.1 (.plus (.num 1) z.2))
    | .map f x =>
      let u ← model f
      let v ← model x
      let p ← asList (some v.1)
      let z ← model (.ap u.1 (.data p.2))
      let t ← asData (some z.1)
      return (.data (.many p.1 t), mapBill u.2 v.2 p.1 z.2)
    | _ => none

theorem estimate_sound (m j : Nat) (hj : m ≤ j) : Predict (estimate m) (eval j) := by
  induction m generalizing j with
  | zero => intro _ _ _ _ h; cases h
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      have subterm : Predict (estimate m) (tree (eval j)) := ih (j+1) (by omega)
      have again : Predict (estimate m) (eval j) := ih j (by omega)
      intro a e z rep ok
      rw [eval]
      cases rep <;> simp only [estimate,bind, Option.bind_eq_some,Option.pure_def,asData_ok,
        asList_ok,Option.some.injEq,reduceCtorEq] at ok
      case data h =>
        subst z
        rw [tree_data h.pure]
        exact charge (n:=0) (volume_ok h) (ret (.data h))
      case prim => subst z; exact charge (n:=0) (Nat.le_refl 1) (ret .prim)
      case lam h => subst z; exact charge (n:=0) (Nat.le_refl 1) (ret (.lam h))
      case ref h =>
        obtain ⟨_,a,rfl⟩ := ok
        exact charge (Nat.le_refl 1) (subterm h a)
      case obj h =>
        obtain ⟨⟨_,_⟩,a,u,e,rfl⟩ := ok
        simp only at e; subst_vars
        rw [tree]
        refine charge (Nat.le_refl 1) (bind_ok (m:=0) (subterm h a) ?_)
        intro x p
        exact ret (.data (by rw [Fits]; exact ⟨_,rfl,p.info⟩))
      case cell h k =>
        obtain ⟨_,a,_,b,_,c,rfl⟩ := ok
        rw [tree]
        refine charge (Nat.le_refl 1) (bind_ok (subterm h a) ?_)
        intro x p
        exact bind_ok (m:=0) (subterm k b) fun _ q => ret (assemble_ok p q c)
      case ap h k =>
        obtain ⟨_,a,_,b,_,c,rfl⟩ := ok
        rw [tree]
        refine charge (Nat.le_refl 1) (bind_ok (subterm h a) ?_)
        intro g p
        exact eager_cost again (eval_runs j) p (subterm k b) c
      case branch c h k =>
        obtain ⟨_,a,_,_,⟨_,_⟩,b,⟨_,_⟩,e,_,p,_,q,rfl⟩ := ok
        simp only at p q; subst_vars
        exact branch_cost (again c a) (again h b) (again k e)
      case logic h k =>
        obtain ⟨_,a,_,_,_,b,_,_,rfl⟩ := ok
        exact logic_cost (again h a) (again k b)
      case filter h k =>
        obtain ⟨_,a,⟨_,_⟩,b,⟨n,s⟩,p,⟨_,_⟩,c,_,q,rfl⟩ := ok
        simp only at p q; subst_vars
        exact filter_cost (subterm h a) (subterm k b) fun _ _ hv hy =>
          again (.ap hv (.data hy)) c
      case map h k =>
        obtain ⟨_,a,⟨_,_⟩,b,⟨n,s⟩,p,⟨_,_⟩,c,_,q,rfl⟩ := ok
        simp only at p q; subst_vars
        exact map_cost (subterm h a) (subterm k b) fun _ _ hv hy =>
          again (.ap hv (.data hy)) c

/-- Pay once for each definition, including unused definitions. Subsequent
    references visit its linked value, not its original expression. -/
def costs (m : Nat) (σ : Store) : Bindings → E → Option B
  | [], t => do
    let z ← estimate m (code σ t)
    let _ ← asData (some z.1)
    return z.2
  | (k,e)::ds,t => do
    let z ← estimate m (code σ e)
    let tail ← costs m (fun y => if k = y then z.1 else σ y) ds t
    return .plus z.2 tail

theorem costs_sound {m j σ δ ds t b} (hj : m ≤ j) (h : Supports σ δ)
    (ok : costs m σ ds t = some b) :
    Within (fun _ => True) b.val (execute (eval j) δ ds t) := by
  induction ds generalizing σ δ b with
  | nil =>
    simp only [costs,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,e,_,_,rfl⟩ := ok
    exact (estimate_sound m j hj (source_ok h t) e).mono (Nat.le_refl _) (by simp)
  | cons p ds ih =>
    rcases p with ⟨name,x⟩
    simp only [costs,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,e,_,tail,rfl⟩ := ok
    rw [execute]
    refine bind_ok (estimate_sound m j hj (source_ok h x) e) ?_
    intro v r
    apply ih _ tail
    intro k
    simp only [save]; split
    · exact r
    · exact h _

def inferWork (fuel : Nat) (schema : S) (ds : Bindings) (t : E) : Option B :=
  (.plus (volume schema) ·) <$> costs fuel (inputStore schema) ds t

/-- The estimate is independent of the measured run. Any sufficient
    recursion depth works, including the analyser's own depth. No
    success hypothesis, finite work assumption or runtime cap is needed. -/
theorem work_sound {m j s ds t input b} (hj : m ≤ j)
    (ok : inferWork m s ds t = some b) (valid : Fits s input) :
    (run j input ds t).work ≤ b.val ∧ (run j input ds t).result ≠ none := by
  rw [inferWork,Option.map_eq_some] at ok
  obtain ⟨w,c,rfl⟩ := ok
  have pos : m ≠ 0 := by
    intro e; subst m
    cases ds with
    | nil => cases c
    | cons x ds => cases x; cases c
  have bound : Within (fun _ => True) (volume s |>.plus w).val (run j input ds t) := by
    unfold run; rw [execute,data_link valid.pure]
    cases j with
    | zero => omega
    | succ j =>
      rw [eval,tree_data valid.pure]
      refine bind_ok (P:=fun v => v = input) (n:=(volume s).val) (m:=w.val)
        (charge (n:=0) (volume_ok valid) (ret rfl)) ?_
      rintro _ rfl
      apply costs_sound hj _ c
      intro k
      unfold inputStore save
      split
      · exact .data valid
      · exact .hole
  refine ⟨bound.1,fun e => ?_⟩
  have h := bound.2
  rw [e] at h; exact h

#print axioms work_sound
#print axioms run_hit
end Wire.Cost
