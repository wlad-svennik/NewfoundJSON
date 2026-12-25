import IndexedRules
import SourceTime

namespace Carry.Gen.Indexed
open Depth

/-- Every inference round reads the same snapshot as the reference
    algorithm. Install candidates only after all rules have fired. -/
def drive (m d : Nat) (e : Source) : Nat → Store → Store × Nat
  | 0,_ => ({},0)
  | fuel+1,s =>
    let b := rules e m s
    let t := install m d s b.rows
    let k := 1+b.ticks
    if t.size = s.size then (s,k)
    else
      let r := drive m d e fuel t
      (r.1,k+r.2)

theorem drive_eq (m d e fuel xs) :
    drive m d e fuel (build xs) =
      let r := Gen.drive m d (Gen.rules e m) fuel xs
      (build (r.1.getD []),r.2) := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [drive,Gen.drive,rules_eq,install_eq,size_build]
    split
    · rfl
    · rw [ih]

def saturate (m d : Nat) (e : Source) :=
  drive m d e (capacity m d+1) {}

theorem saturate_eq (m d e) :
    saturate m d e =
      let r := Gen.saturate m d (Gen.rules e m)
      (build (r.1.getD []),r.2) :=
  drive_eq m d e _ []

/-- Keep the last occurrence, including its place in the output. -/
def collect {α : Type} [DecidableEq α] [Hashable α] : List α → List α × Std.HashSet α
  | [] => ([],∅)
  | a::xs =>
    let (ys,seen) := collect xs
    if a ∈ seen then (ys,seen) else (a::ys,seen.insert a)

theorem collect_eq {α : Type} [DecidableEq α] [Hashable α] (xs : List α) :
    (collect xs).1 = Gen.unique xs ∧ (∀ a, a ∈ (collect xs).2 ↔ a ∈ Gen.unique xs) := by
  induction xs with
  | nil => simp [collect,Gen.unique]
  | cons a xs ih =>
    simp only [collect,Gen.unique,ih.2,ih.1]
    split
    · exact ⟨rfl,ih.2⟩
    · simp [ih.2]
      intro b;rw [@eq_comm _ a b]

def ids {α : Type} [DecidableEq α] [Hashable α] (s : DB) (k : Rel) (f : Fact → α) :=
  (collect ((s.filter fun r => r.rel == k).map f)).1

theorem ids_eq {α : Type} [DecidableEq α] [Hashable α] (xs k) (f : Fact → α) :
    ids xs k f = Gen.ids xs k f := (collect_eq _).1

def pack (s : Store) (width d keyMax : Nat) : Evidence where
  n := width
  d := d
  keys := List.range (keyMax+1)
  res := (ids s.rows .res (fun r => (r.x.site,r.x.h))).map fun k => (k,port s (result k.1 k.2))
  kids := (ids s.rows .kid (fun r => (r.x,r.index.natAbs))).map fun k => (k,port s (field k.1 k.2))
  answers := (ids s.rows .call (fun r => (r.x,r.y))).map fun k => (k,port s (reply k.1 k.2))
  copies := ids s.rows .copy (fun r => (r.x,r.index))
  merges := ids s.rows .merge (fun r => (r.x,r.y))
  free := (ids s.rows .capture (fun r => r.x.site)).map fun i =>
    (i,(bucket s (.captures i)).map fun r => r.index.natAbs)
  root := port s (result 0 [])

theorem slots_eq (xs i) :
    ((bucket (build xs) (.captures i)).map fun r => r.index.natAbs) = slots xs i := by
  rw [bucket_build,slots]
  congr 2
  funext r
  apply Bool.eq_iff_iff.mpr
  unfold group
  cases r.rel <;> simp

theorem pack_eq (xs w d k) : pack (build xs) w d k = Gen.pack xs w d k := by
  simp only [pack,Gen.pack,rows_build,ids_eq,result_port,field_port,reply_port,slots_eq]

def proposeTree (src : String) (d : Nat) (x : Bridge.E) : Request × Nat :=
  let ks := keys x
  let e := convert ks x 1 false 0
  let m := domain (bytes x)
  let r := saturate m d e.lower
  (⟨src,ks,e,d,pack r.1 e.lower.size d (nodes x)⟩,r.2)

def propose (src : String) (d : Nat) : Option Request := do
  let (ds,x) ← (Native.Text.parse src).toOption
  return (proposeTree src d (wrap ds x)).1

def generate (src : String) (d : Nat) : Option Request := do
  let r ← propose src d
  if (Front.validate r).isSome then some r else none

def run (src : String) (d : Nat) : Option (Except String Bridge.E) := do
  let r ← propose src d
  runChecked r.keys r.text r.source r.depth r.evidence

theorem tree_eq (src d x) : proposeTree src d x = Gen.proposeTree src d x := by
  simp only [proposeTree,Gen.proposeTree,saturate_eq,pack_eq]
theorem propose_eq (src d) : propose src d = Gen.propose src d := by
  simp only [propose,Gen.propose,tree_eq]
theorem generate_eq (src d) : generate src d = Gen.generate src d := by
  rw [generate,Gen.generate,propose_eq]
theorem run_eq (src d) : run src d = Gen.run src d := by
  rw [run,Gen.run,propose_eq]

theorem preserves {src d r} (h : Gen.generate src d = some r) : generate src d = some r :=
  (generate_eq src d).trans h

theorem certificate_sound {s d r} (h : generate s d = some r) :
    r.text = s ∧ r.depth = d ∧ Depth.check r.source d r.evidence = true ∧
    ∃ ds x, Native.Text.parse s = .ok (ds,x) ∧ Aligned ds x r.source :=
  Gen.certificate_sound ((generate_eq s d).symm.trans h)

#print axioms tree_eq
#print axioms generate_eq
#print axioms run_eq
#print axioms certificate_sound
end Carry.Gen.Indexed
