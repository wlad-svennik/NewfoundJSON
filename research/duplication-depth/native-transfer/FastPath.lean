import Sweep
namespace Carry.Quick
open Gen

def proposeTree (src : String) (d : Nat) (x : Bridge.E) : Request :=
  let ks := keys x
  let e := convert ks x 1 false 0
  let lower := e.lower
  let s := Incremental.infer (domain (bytes x)) d lower
  ⟨src,ks,e,d,Indexed.pack s lower.size d (nodes x)⟩

def propose (src : String) (d : Nat) : Option Request := do
  let (ds,x) ← (Native.Text.parse src).toOption
  return proposeTree src d (wrap ds x)

def generate (src : String) (d : Nat) : Option Request := do
  let r ← propose src d
  if (FastCheck.validate r).isSome then some r else none

def execute (r : Request) := Front.after (FastCheck.validate r)

def run (src : String) (d : Nat) : Option (Except String Bridge.E) := do
  let r ← propose src d
  execute r

def replay (line : String) : Option (Except String Bridge.E) := do
  let r ← (decode line).toOption
  execute r

theorem tree_eq (src d x) : proposeTree src d x = (Gen.proposeTree src d x).1 := by
  rw [← Incremental.tree_eq,proposeTree,Incremental.proposeTree,Incremental.infer_eq]

theorem propose_eq (src d) : propose src d = Gen.propose src d := by
  simp only [propose,Gen.propose,tree_eq]

theorem generate_eq (src d) : generate src d = Gen.generate src d := by
  simp only [generate,Gen.generate,propose_eq,FastCheck.validate_eq]

theorem execute_eq (r) :
    execute r = runChecked r.keys r.text r.source r.depth r.evidence := by
  rw [execute,FastCheck.validate_eq,Front.validate_exact]

theorem run_eq (src d) : run src d = Gen.run src d := by
  simp only [run,Gen.run,propose_eq,execute_eq]

theorem replay_eq (line) : replay line = Carry.replay line := by
  simp only [replay,Carry.replay,execute_eq]

theorem certificate_sound {s d r} (h : generate s d = some r) :
    r.text = s ∧ r.depth = d ∧ Depth.check r.source d r.evidence = true ∧
    ∃ ds x, Native.Text.parse s = .ok (ds,x) ∧ Aligned ds x r.source :=
  Gen.certificate_sound ((generate_eq s d).symm.trans h)

#print axioms propose_eq
#print axioms generate_eq
#print axioms run_eq
#print axioms replay_eq
#print axioms certificate_sound
end Carry.Quick
