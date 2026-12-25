import Generate
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

namespace Depth
deriving instance Hashable for K, T
end Depth
namespace Carry.Gen
deriving instance Hashable for Rel, Fact

namespace Indexed
open Depth Std

/-- A read of a port fixes all fields except the result register. -/
def key (r : Fact) : Fact := {r with z := sc 0}

inductive Group where
  | results (h : H)
  | children (t : T)
  | captures (i : Nat)
  | active
  | other
  deriving DecidableEq, Hashable

def group (r : Fact) : Group :=
  match r.rel with
  | .kid => .children r.x
  | .res => .results r.x.h
  | .capture => .captures r.x.site
  | .call | .copy | .merge => .active
  | _ => .other

structure Store where
  rows : DB := []
  size : Nat := 0
  seen : HashSet Fact := ∅
  ports : HashMap Fact Port := ∅
  groups : HashMap Group DB := ∅
  positions : HashMap Int DB := ∅

def push (s : Store) (r : Fact) : Store :=
  let g := group r
  let k := key r
  { rows := r::s.rows, size := s.size+1
    seen := s.seen.insert r
    ports := s.ports.insert k (r.z::s.ports.getD k [])
    groups := s.groups.insert g (r::s.groups.getD g [])
    positions := if r.rel = .kid then s.positions.insert r.index
        (r::s.positions.getD r.index []) else s.positions }

/-- Specification of the index. The implementation starts empty and
    maintains the index incrementally, in the same order as the list. -/
def build : DB → Store
  | [] => {}
  | r::rs => push (build rs) r

@[simp] theorem rows_build (xs) : (build xs).rows = xs := by
  induction xs <;> simp [build,push, *]
@[simp] theorem size_build (xs) : (build xs).size = xs.length := by
  induction xs <;> simp [build,push, *]
@[simp] theorem seen_build (xs r) : (build xs).seen.contains r = xs.contains r := by
  induction xs with
  | nil => simp [build]
  | cons a xs ih =>
    simp only [build,push,HashSet.contains_insert,ih,List.contains_cons]
    apply Bool.eq_iff_iff.mpr;simp only [Bool.or_eq_true,beq_iff_eq];rw [@eq_comm _ a r]

def bucket (s : Store) (g : Group) := s.groups.getD g []
@[simp] theorem bucket_build (xs g) :
    bucket (build xs) g = xs.filter (fun r => group r == g) := by
  induction xs with
  | nil => simp [bucket,build]
  | cons r xs ih =>
    unfold bucket at *
    simp only [build,push,HashMap.getD_insert,List.filter_cons,beq_iff_eq]
    split
    · subst g;rw [ih]
    · exact ih

def port (s : Store) (p : Dest) : Port := s.ports.getD (p (sc 0)) []

theorem port_eq (p : Dest) (h : ∀ z, p z = {p (sc 0) with z := z}) (xs : DB) :
    port (build xs) p = readPort xs p := by
  have iff (r : Fact) : key r = p (sc 0) ↔ r = p r.z := by
    constructor
    · intro e
      have b := congrArg (fun x : Fact => {x with z := r.z}) e
      rw [h r.z];exact b
    · intro e
      have b := congrArg key e
      rw [h r.z] at b
      exact b.trans (h (sc 0)).symm
  induction xs with
  | nil => simp [port,build,readPort]
  | cons r xs ih =>
    unfold port readPort at *
    simp only [build,push,HashMap.getD_insert,List.filterMap_cons,beq_iff_eq]
    by_cases e : key r = p (sc 0)
    · rw [if_pos e,if_pos ((iff r).mp e),e,ih]
    · rw [if_neg e,if_neg (mt (iff r).mpr e),ih]

@[simp] theorem result_port (xs i h) :
    port (build xs) (result i h) = readPort xs (result i h) :=
  port_eq _ (fun _ => rfl) _
@[simp] theorem field_port (xs t i) :
    port (build xs) (field t i) = readPort xs (field t i) :=
  port_eq _ (by intro;unfold field;split <;> rfl) _
@[simp] theorem reply_port (xs f a) :
    port (build xs) (reply f a) = readPort xs (reply f a) :=
  port_eq _ (fun _ => rfl) _

/-- A pattern projection needs children in insertion order even when
    several different arrays can supply the same slot. -/
def project (s : Store) (ts : Port) (i : Nat) : Port :=
  let parents := HashSet.ofList ts
  (s.positions.getD i []).filterMap fun r =>
    if parents.contains r.x then some r.z else none

@[simp] theorem project_eq (xs ts i) :
    project (build xs) ts i = Gen.project xs ts i := by
  induction xs with
  | nil => simp [project,build,Gen.project]
  | cons r xs ih =>
    unfold project Gen.project at *
    simp only [build,push,List.filterMap_cons,HashSet.contains_ofList,List.contains_iff_mem,beq_iff_eq] at *
    by_cases k : r.rel = .kid
    · simp only [if_pos k,HashMap.getD_insert,beq_iff_eq]
      by_cases j : r.index = ↑i
      · rw [if_pos j,j,List.filterMap_cons]
        simp [k,ih,HashSet.contains_ofList]
      · simp [j,ih]
    · simp [k,ih]

def add (m d : Nat) (s : Store) (r : Fact) : Store :=
  if !(s.seen.contains r) && legal m d r then push s r else s

@[simp] theorem add_eq (m d xs r) :
    add m d (build xs) r = build (addFresh m d xs r) := by
  simp only [add,addFresh,seen_build];rw [Bool.and_comm];split <;> rfl

def install (m d : Nat) (s : Store) (out : DB) := out.foldl (add m d) s
@[simp] theorem install_eq (m d xs out) :
    install m d (build xs) out = build (insertAll m d xs out) := by
  unfold install insertAll
  induction out generalizing xs with
  | nil => rfl
  | cons a out ih => rw [List.foldl_cons,List.foldl_cons,add_eq,ih]

/-- Keep the old logical counter as well as the exact sequence of
    emitted facts. A skipped row used to cost one test and one join. -/
def restore (k : Nat) (b : Batch) : Batch :=
  ⟨b.rows,2*k+b.ticks,Nat.le_trans b.pays (Nat.le_add_left _ _)⟩

def restricted (s : Store) (g : Group) (f : Fact → Batch) :=
  let rs := bucket s g
  restore (s.size-rs.length) (loop rs f)

theorem filtered (xs : DB) (test : Fact → Bool) (f : Fact → Batch) :
    restore (xs.length-(xs.filter test).length) (loop (xs.filter test) f) =
      loop xs (fun r => if test r then f r else skip) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have le := List.length_filter_le test xs
    simp only [loop,List.foldr_cons] at *
    rw [List.filter_cons,← ih]
    split
    · simp only [List.foldr_cons,List.length_cons,restore,join,Batch.mk.injEq]
      exact ⟨trivial,by omega⟩
    · simp only [List.length_cons,restore,join,skip,List.nil_append,Batch.mk.injEq]
      exact ⟨trivial,by omega⟩

theorem restricted_eq (xs g) (f : Fact → Batch) :
    restricted (build xs) g f = loop xs (fun r => if group r = g then f r else skip) := by
  simp only [restricted,bucket_build,size_build,filtered,beq_iff_eq]

#print axioms install_eq
#print axioms restricted_eq
end Indexed
end Carry.Gen
