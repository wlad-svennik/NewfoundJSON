import ReplayControl
namespace Wire.Cost
open Bridge Native

theorem replay_data {model go a e s b} (r : Replay model go) (h : Rep a e)
    (ok : model a = some (.data s,b)) : ReplaysData go e := by
  intro v hv
  obtain ⟨hit,rep⟩ := r h ok hv
  exact ⟨hit,rep.info.pure⟩

theorem replay_app {model go f a g x u w z v}
    (cur : Replay model (tree go)) (again : Replay model go)
    (hf : Rep f g) (ha : Rep a x) (p : model f = some u) (q : model a = some w)
    (ok : price model u.1 w.1 = some z) (r : Run .eval (.ap g x) v) :
    Hit (tree go (.ap g x)) v := by
  cases r with
  | lazy mem rf _ =>
    have h := (cur hf p rf).2
    generalize u.1 = fn at h ok
    generalize w.1 = arg at ok
    cases h <;> try cases ok
    case data h => cases h.pure
    case prim =>
      simp at mem; rcases mem with rfl|rfl|rfl <;> cases arg <;> cases ok
  | strict rf ra rc =>
    obtain ⟨hit,rep⟩ := cur hf p rf
    obtain ⟨hitA,repA⟩ := cur ha q ra
    rw [tree]; apply paid; apply continue_hit hit
    unfold invoke; apply paid
    split
    · exact (eager ok rep (by simp) rfl).elim
    · exact (eager ok rep (by simp) rfl).elim
    · exact (eager ok rep (by simp) rfl).elim
    · exact continue_hit hitA (replay_call again rep repA ok rc)

theorem replay (m j : Nat) (hj : m ≤ j) : Replay (estimate m) (eval j) := by
  induction m generalizing j with
  | zero => intro _ _ _ _ _ h; cases h
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      have cur : Replay (estimate m) (tree (eval j)) := ih (j+1) (by omega)
      have again : Replay (estimate m) (eval j) := ih j (by omega)
      intro a e z v h ok r
      suffices Hit (eval (j+1) e) v by
        refine ⟨this,?_⟩
        have bound := (estimate_sound _ _ hj h ok).2
        rw [show (eval (j+1) e).result = _ from this] at bound
        exact bound
      rw [eval]
      cases h <;> simp only [estimate,bind,Option.bind_eq_some,Option.pure_def,asData_ok,
        asList_ok,Option.some.injEq,reduceCtorEq] at ok
      case data h =>
        rw [data_id h.pure r,tree_data h.pure]; rfl
      case lam | prim => cases r; rfl
      case ref h =>
        obtain ⟨_,p,_⟩ := ok
        cases r with | global g => exact paid (cur h p g).1
      case obj h =>
        obtain ⟨_,p,_⟩ := ok
        cases r with | object g =>
        rw [tree]; apply paid; apply continue_hit (cur h p g).1; rfl
      case cell h k =>
        obtain ⟨_,p,_,q,_⟩ := ok
        cases r with | cell x y =>
        rw [tree]; apply paid
        apply continue_hit (cur h p x).1
        apply continue_hit (cur k q y).1; rfl
      case ap h k =>
        obtain ⟨_,p,_,q,_,b,_⟩ := ok
        exact replay_app cur again h k p q b r
      case branch c h k =>
        obtain ⟨⟨_,_⟩,a,_,p,⟨_,_⟩,b,⟨_,_⟩,d,_,q,_,s,_⟩ := ok
        simp only at p q s; subst_vars
        exact branch_hit (replay_data again c a) (replay_data again h b)
          (replay_data again k d) r
      case logic h k =>
        obtain ⟨⟨_,_⟩,a,_,p,⟨_,_⟩,b,_,q,_⟩ := ok
        simp only at p q; subst_vars
        exact logic_hit (replay_data again h a) (replay_data again k b) r
      case filter h k =>
        obtain ⟨_,a,⟨_,_⟩,b,⟨n,s⟩,p,_,c,_⟩ := ok
        simp only at p; subst_vars
        exact filter_hit (fun hv => cur h a hv) (fun hv =>
          ⟨(cur k b hv).1,(cur k b hv).2.info⟩)
          (fun _ _ _ pf px hv => (again (.ap pf (.data px)) c hv).1) r
      case map h k =>
        obtain ⟨_,a,⟨_,_⟩,b,⟨n,s⟩,p,_,c,_⟩ := ok
        simp only at p; subst_vars
        exact map_hit (fun hv => cur h a hv) (fun hv =>
          ⟨(cur k b hv).1,(cur k b hv).2.info⟩)
          (fun _ _ _ pf px hv => (again (.ap pf (.data px)) c hv).1) r

theorem replay_defs {m j σ δ ds t b v} (hj : m ≤ j) (h : Supports σ δ)
    (ok : costs m σ ds t = some b) (r : Exec δ ds t v) :
    Hit (execute (eval j) δ ds t) v := by
  induction r generalizing σ b with
  | done r =>
    simp only [costs,bind,Option.bind_eq_some] at ok
    obtain ⟨_,e,_⟩ := ok
    exact (replay m j hj (source_ok h _) e r).1
  | more r _ ih =>
    simp only [costs,bind,Option.bind_eq_some] at ok
    obtain ⟨_,e,_,tail,_⟩ := ok
    obtain ⟨a,p⟩ := replay m j hj (source_ok h _) e r
    rw [execute]
    apply continue_hit a
    apply ih _ tail
    intro k
    simp only [save]; split
    · exact p
    · exact h _

/-- A cost-certified program producing a result in the original interpreter
    produces that very result in the meter, within its static bound. -/
theorem native_work {m j s ds t input b v} (hj : m ≤ j)
    (ok : inferWork m s ds t = some b) (valid : Fits s input)
    (r : Native.run (("INPUT",input)::ds) t = .ok v) :
    (run j input ds t).result = some (.ok v) ∧ (run j input ds t).work ≤ b.val := by
  refine ⟨?_,(work_sound hj ok valid).1⟩
  rw [inferWork,Option.map_eq_some] at ok
  obtain ⟨_,c,_⟩ := ok
  have pos : m ≠ 0 := by
    intro e; subst m
    cases ds with
    | nil => cases c
    | cons x ds => cases x; cases c
  cases (run_sound r).2.1 with
  | more hi he =>
    rw [data_link valid.pure] at hi
    cases data_id valid.pure hi
    have sup : Supports (inputStore s) (save emptyDefs "INPUT" input) := by
      intro k; unfold inputStore save; split
      · exact .data valid
      · exact .hole
    have hit := replay_defs hj sup c he
    unfold run
    rw [execute,data_link valid.pure]
    cases j with
    | zero => omega
    | succ j =>
      rw [eval,tree_data valid.pure]
      exact hit

#print axioms native_work
end Wire.Cost
