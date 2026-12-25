import Incremental
namespace Carry.Gen.Incremental

def mask (ks : List UInt64) := ks.foldr (fun k a => ((1:UInt64) <<< k) ||| a) 0
theorem bit (k : UInt64) (ks : List UInt64) (h : k ∈ ks) :
    (mask ks).toBitVec.getLsbD (k.toNat % 64) = true := by
  induction ks with
  | nil => contradiction
  | cons a ks ih =>
    unfold mask at *
    rw [List.foldr_cons,UInt64.toBitVec_or,BitVec.getLsbD_or]
    rcases List.mem_cons.mp h with e|e
    · subst a
      simp [UInt64.toBitVec_shiftLeft,BitVec.shiftLeft_eq,BitVec.getLsbD_shiftLeft,
         BitVec.toNat_umod, Nat.mod_lt _ (by decide : 0 < 64)]
    · simp [ih e]

theorem mask_hit (ks ds : Deps) :
    ((mask ks &&& mask ds != 0) && hit (Std.HashSet.ofList ds) ks) =
      hit (Std.HashSet.ofList ds) ks := by
  by_cases h : hit (Std.HashSet.ofList ds) ks = true
  · have e := List.any_eq_true.mp h
    obtain ⟨k,hk,hd⟩ := e
    simp only [Std.HashSet.contains_ofList,List.contains_iff_mem] at hd
    have ne : mask ks &&& mask ds ≠ 0 := by
      intro eq
      have b := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (k.toNat % 64)) eq
      simp [UInt64.toBitVec_and,BitVec.getLsbD_and,bit k ks hk,bit k ds hd] at b
    simp [ne]
  · simp [Bool.eq_false_iff.mpr h]

/-- A disjoint 64-bit mask avoids probing the set of changed slots.
    On overlap we perform the original test, even on hash collisions. -/
structure Marked where
  job : Task
  bits : UInt64

def mark (j : Task) : Marked := ⟨j,mask (j.deps.getD [])⟩

/-- Fuse scheduling and execution. No intermediate output record or
    empty batch is allocated for a task whose inputs are unchanged. -/
def awaken (dirty : Dirty) (j : Task) : Task :=
  match j.deps with
  | none => j
  | some ks => wake dirty j.action ks

def park (done : Done) : List Task :=
  done.map fun z => ⟨z.1,some z.2.2⟩

@[inline] def runTask (s : Indexed.Store) (a : Action) (tail : DB × List Marked) :=
  let r := a.read s
  (r.1 ++ tail.1, mark (Task.mk a (some r.2)) :: tail.2)

def sweep (s : Indexed.Store) (ds : Deps) (js : List Marked) : DB × List Marked :=
  let changed := mask ds
  let dirty := Std.HashSet.ofList ds
  js.foldr (fun j tail => match j.job.deps with
    | some ks => if (j.bits &&& changed != 0) && hit dirty ks then
        runTask s j.job.action tail else (tail.1,j::tail.2)
    | none => runTask s j.job.action tail) ([],[])

theorem sweep_eq (s ds) (js : List Task) :
    sweep s ds (js.map mark) =
    let b := batch s (js.map (awaken (Std.HashSet.ofList ds)))
    (collected b,(park b).map mark) := by
  induction js with
  | nil => rfl
  | cons a js ih =>
    unfold sweep at *
    dsimp only at *
    rw [List.map_cons,List.foldr_cons,ih]
    obtain ⟨a,_|ks⟩ := a
    · rfl
    · simp only [mark,Option.getD_some,mask_hit]
      cases e : hit (Std.HashSet.ofList ds) ks <;>
        simp only [batch,collected,park,awaken,wake,e,evaluate,runTask,List.map_cons,
          List.flatMap_cons,List.nil_append,Bool.false_eq_true,if_true,if_false,mark,Option.getD_some]

def extend (e : Depth.Source) (m : Nat) (delta : DB) (js : List Task) :=
  splice ((delta.filter fun r => Indexed.group r == .active).map fun r =>
    Task.mk (fire e.program m r) none) js

theorem extend_eq (e m delta done) :
    (extend e m delta (park done)).map (awaken (Std.HashSet.ofList (delta.flatMap writes))) = resume e m delta done := by
  cases done <;> simp [changes,extend,splice,park,resume,List.map_map,Function.comp_def,awaken]

open Indexed Std Depth

/-- Split the record before inserting, so the runtime can reuse the
    uniquely owned backing arrays rather than copying them per row. -/
@[noinline] def pushParts (rows : DB) (size : Nat) (seen : HashSet Fact)
    (ports : HashMap Fact Port) (groups : HashMap Group DB)
    (positions : HashMap Int DB) (r : Fact) : Store :=
  let g := group r
  let k := key r
  { rows := r::rows, size := size+1
    seen := seen.insert r
    ports := ports.insert k (r.z::ports.getD k [])
    groups := groups.insert g (r::groups.getD g [])
    positions := if r.rel = .kid then positions.insert r.index
        (r::positions.getD r.index []) else positions }

def pushFast (s : Store) (r : Fact) : Store :=
  pushParts s.rows s.size s.seen s.ports s.groups s.positions r

def installFast (m d : Nat) (s : Store) (out : DB) :=
  out.foldl (fun a r => if !(a.seen.contains r) && legal m d r then pushFast a r else a) s

theorem installFast_eq (m d s out) : installFast m d s out = Indexed.install m d s out := rfl

def extendMarked (e : Depth.Source) (m : Nat) (delta : DB) (js : List Marked) :=
  splice ((delta.filter fun r => Indexed.group r == .active).map fun r =>
    mark (Task.mk (fire e.program m r) none)) js

theorem extendMarked_eq (e m delta js) :
    extendMarked e m delta (js.map mark) = (extend e m delta js).map mark := by
  cases js <;> simp [extendMarked,extend,splice,List.map_map,Function.comp_def]

def propagate (m d : Nat) (e : Depth.Source) :
    Nat → Indexed.Store → Deps → List Marked → Indexed.Store
  | 0,_,_,_ => {}
  | fuel+1,s,dirty,js =>
    let old := s.size
    let (out,waiting) := sweep s dirty js
    let t := installFast m d s out
    if t.size = old then t
    else
      let delta := t.rows.take (t.size - old)
      propagate m d e fuel t (delta.flatMap writes) (extendMarked e m delta waiting)

theorem propagate_eq (m d e fuel s dirty) (js : List Task) :
    propagate m d e fuel s dirty (js.map mark) = drive m d e fuel s (js.map (awaken (Std.HashSet.ofList dirty))) := by
  induction fuel generalizing s dirty js with
  | zero => rfl
  | succ n ih =>
    simp only [propagate,drive,installFast_eq,sweep_eq,extendMarked_eq,ih,extend_eq]

def infer (m d : Nat) (e : Depth.Source) :=
  propagate m d e (capacity m d+1) {} [] [mark ⟨root e,none⟩]

theorem infer_eq (m d e) : infer m d e = saturate m d e := by
  exact propagate_eq m d e _ {} [] [⟨root e,none⟩]
#print axioms infer_eq
end Carry.Gen.Incremental
