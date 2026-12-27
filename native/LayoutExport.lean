import CLI

namespace Native.Layout
open Bridge

theorem solve_bind {α β : Type} (g : Grammar α) (k : α → Grammar β) :
    solve (g.bind k) = (solve g).bind (fun a => solve (k a)) := by
  induction g with
  | done => rfl
  | error => rfl
  | read l ls f ih =>
    simp only [Grammar.bind, solve]
    cases parse ls with
    | none => rfl
    | some r =>
      rcases r with ⟨n,t⟩
      exact ih n t

theorem read_program_ast {src ts ds t} (h : readProgram src = .ok (ts,ds,t)) :
    (Text.program ts).1 = .ok (ds,t) := by
  change solve ((tokens src).bind (fun us =>
    (liftResult (Text.program us).1).bind (fun e => .done (us,e)))) = _ at h
  rw [solve_bind] at h
  cases hp : solve (tokens src) with
  | error msg => rw [hp] at h; contradiction
  | ok us =>
    rw [hp] at h
    change solve ((liftResult (Text.program us).1).bind (fun e => .done (us,e))) = _ at h
    cases ha : (Text.program us).1 with
    | error msg => rw [ha] at h; contradiction
    | ok x =>
      rw [ha] at h
      change Except.ok (us,x) = Except.ok (ε := String) (ts,ds,t) at h
      cases h
      exact ha

theorem export_exact {ts s} (h : exportTokens ts = .ok s) : Text.lex s = .ok ts := by
  let out := String.intercalate " " (ts.map fun t =>
    if t.startsWith "\"" then quote (t.drop 1) else t)
  unfold exportTokens at h
  dsimp only at h
  cases he : Text.lex out with
  | error _ => rw [he] at h; contradiction
  | ok ys =>
    rw [he] at h
    by_cases e : ys = ts
    · subst ys
      simp [Except.bind, bind, pure, Except.pure] at h
      rw [← h]
      exact he
    · simp [e, Except.bind, bind, throw, MonadExceptOf.throw] at h

/-- Native users and consumers of --to-nfj see exactly the same parse.
    No well-scopedness assumption is needed here, even for open plans. -/
theorem translation_preserves_parse {src out} (h : translate src = .ok out) :
    ∃ ts ds t, Parses src ts ds t ∧ Text.parse out = .ok (ds,t) := by
  unfold translate at h
  cases hr : readProgram src with
  | error _ => rw [hr] at h; contradiction
  | ok x =>
    rcases x with ⟨ts,ds,t⟩
    rw [hr] at h
    dsimp only at h
    split at h
    case isFalse => contradiction
    have he := export_exact (ts := ts) (s := out) h
    refine ⟨_,_,_,read_iff.mp hr,?_⟩
    unfold Text.parse
    rw [he]
    exact read_program_ast hr

#print axioms translation_preserves_parse
end Native.Layout
