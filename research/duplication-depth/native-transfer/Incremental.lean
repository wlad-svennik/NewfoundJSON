import Worklist
import FastCheck
namespace Carry.Gen.Incremental
open Depth Indexed

abbrev Done := List (Action × DB × Deps)
def batch (s : Store) (js : List Task) : Done :=
  js.map fun j => (j.action,evaluate s j)
def collected (b : Done) := b.flatMap fun j => j.2.1

theorem collected_eq (s js) : collected (batch s js) = outputs s js := by
  simp [batch,collected,outputs,List.flatMap_map,Function.comp_def]

/-- The root is first. Insert newly discovered active rows immediately
    behind it, in store order. Only tasks with changed inputs are woken. -/
def splice {α : Type} (fresh : List α) : List α → List α
  | [] => fresh
  | r::rs => r :: (fresh ++ rs)

def resume (e : Source) (m : Nat) (delta : DB) (done : Done) :=
  let dirty := changes delta
  let fresh := (delta.filter fun r => group r == .active).map fun r =>
    Task.mk (fire e.program m r) none
  let old := done.map fun a => wake dirty a.1 a.2.2
  splice fresh old

def Ordered (e : Source) (m : Nat) (xs : DB) (js : List Task) :=
  js.map Task.action = jobs e m (build xs)

theorem project_splice (f g : List Task) :
    (splice f g).map Task.action = splice (f.map Task.action) (g.map Task.action) := by
  cases g <;> simp [splice]

theorem resume_order {e m xs js} (h : Ordered e m xs js) (delta) :
    Ordered e m (delta ++ xs) (resume e m delta (batch (build xs) js)) := by
  unfold Ordered at *
  unfold resume
  simp only [project_splice,batch,List.map_map,Function.comp_def,wake]
  rw [h]
  simp only [jobs,bucket_build,List.filter_append,List.map_append,splice]

theorem splice_mem {f g : List Task} {x} (h : x ∈ splice f g) : x ∈ f ∨ x ∈ g := by
  cases g with
  | nil => exact .inl h
  | cons a g =>
    simp only [splice,List.mem_cons,List.mem_append] at h
    simp only [List.mem_cons]
    exact h.elim (fun e => .inr (.inl e)) (fun e => e.imp_right Or.inr)

theorem resume_ready {e m d xs js delta}
    (h : ∀ j ∈ js, Ready m d xs j)
    (new : insertAll m d xs (outputs (build xs) js) = delta ++ xs) :
    ∀ j ∈ resume e m delta (batch (build xs) js), Ready m d (delta ++ xs) j := by
  intro j hj
  rcases splice_mem hj with a|b
  · rcases List.mem_map.mp a with ⟨r,_,rfl⟩
    intro ks he;contradiction
  · rcases List.mem_map.mp b with ⟨z,hz,rfl⟩
    rcases List.mem_map.mp hz with ⟨j,oldj,rfl⟩
    have q := safe_after h oldj
    rw [new] at q
    exact wake_ready q

theorem step_eq {m d xs js e} (h : ∀ j ∈ js, Ready m d xs j) (o : Ordered e m xs js) :
    insertAll m d xs (outputs (build xs) js) =
    insertAll m d xs (Indexed.rules e m (build xs)).rows := by
  rw [outputs_eq h xs (fun _ h => h),← jobs_eq,← o,List.flatMap_map]

def drive (m d : Nat) (e : Source) : Nat → Store → List Task → Store
  | 0,_,_ => {}
  | fuel+1,s,js =>
    let old := s.size
    let done := batch s js
    let t := install m d s (collected done)
    if t.size = old then t
    else
      let delta := t.rows.take (t.size - old)
      drive m d e fuel t (resume e m delta done)

/-- The invariant couples the pending and sleeping tasks to the exact
    active rows of the snapshot. No saturation or acceptance premise. -/
theorem drive_eq (m d e fuel xs js)
    (h : ∀ j ∈ js, Ready m d xs j) (o : Ordered e m xs js) :
    drive m d e fuel (build xs) js = (Indexed.drive m d e fuel (build xs)).1 := by
  induction fuel generalizing xs js with
  | zero => rfl
  | succ n ih =>
    obtain ⟨delta,l⟩ := extends_by m d xs (outputs (build xs) js)
    have r := (step_eq h o).symm.trans l
    simp only [drive,Indexed.drive,collected_eq,install_eq,l,r,size_build,rows_build]
    split
    · rename_i hsize
      simp at hsize;subst delta;rfl
    · have eq : (delta ++ xs).take ((delta ++ xs).length - xs.length) = delta := by simp
      rw [eq]
      exact ih _ _ (resume_ready h l) (resume_order o delta)

def saturate (m d : Nat) (e : Source) :=
  drive m d e (capacity m d+1) {} [⟨root e,none⟩]

theorem saturate_eq (m d e) : saturate m d e = (Indexed.saturate m d e).1 := by
  apply drive_eq m d e _ []
  · simp [Ready]
  · simp [Ordered,jobs]

def proposeTree (src : String) (d : Nat) (x : Bridge.E) : Request :=
  let ks := keys x
  let e := convert ks x 1 false 0
  let m := domain (bytes x)
  let lower := e.lower
  let s := saturate m d lower
  ⟨src,ks,e,d,Indexed.pack s lower.size d (nodes x)⟩

def propose (src : String) (d : Nat) : Option Request := do
  let (ds,x) ← (Native.Text.parse src).toOption
  return proposeTree src d (wrap ds x)

def generate (src : String) (d : Nat) : Option Request := do
  let r ← propose src d
  if (FastCheck.validate r).isSome then some r else none

def run (src : String) (d : Nat) : Option (Except String Bridge.E) := do
  let r ← propose src d
  Front.after (FastCheck.validate r)

theorem tree_eq (src d x) : proposeTree src d x = (Gen.proposeTree src d x).1 := by
  rw [← Indexed.tree_eq,proposeTree,Indexed.proposeTree,saturate_eq]

theorem propose_eq (src d) : propose src d = Gen.propose src d := by
  simp only [propose,Gen.propose,tree_eq]

theorem generate_eq (src d) : generate src d = Gen.generate src d := by
  simp only [generate,Gen.generate,propose_eq,FastCheck.validate_eq]

theorem run_eq (src d) : run src d = Gen.run src d := by
  simp only [run,Gen.run,propose_eq,FastCheck.validate_eq,Front.validate_exact]

#print axioms drive_eq
#print axioms generate_eq
#print axioms run_eq
end Carry.Gen.Incremental
