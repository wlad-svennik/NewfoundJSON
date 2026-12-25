import CompareWork
namespace Carry.Work
open Bridge

def space (p : P) := pins p + pBytes p

def volumeNames : List String → Nat
  | [] => 0
  | s::xs => 1+len s+volumeNames xs

theorem sumNames (xs ys) :
    volumeNames (xs++ys) = volumeNames xs+volumeNames ys := by
  induction xs <;> simp [volumeNames, *,Nat.add_assoc]

theorem names_size (p : P) : volumeNames (names p) ≤ space p ∧ (names p).length ≤ pins p := by
  induction p <;>
    simp only [space,names,pins,pBytes,List.length_cons,List.length_nil,List.length_append,
      volumeNames,len,sumNames] at * <;> constructor <;> omega

def nameTime : P → Nat
  | .cons l r => 1+nameTime l+nameTime r+(names l).length
  | _ => 1

theorem name_time {p M} (h : pins p ≤ M) : nameTime p ≤ (1+M)*pins p := by
  induction p with
  | cons l r i j =>
    rw [pins] at h
    have := i (by omega);have := j (by omega);have := (names_size l).2
    rw [nameTime,pins,Nat.mul_add (1+M),Nat.mul_add (1+M),Nat.mul_one]
    omega
  | _ => simp [nameTime,pins]

def seek (k : String) : List String → Nat
  | [] => 1
  | a::xs => 2+len a+len k + if k = a then 0 else seek k xs

theorem seek_time (k xs) : seek k xs ≤ (2+len k)*volumeNames xs+1 := by
  induction xs with
  | nil => simp [seek,volumeNames]
  | cons a xs ih =>
    rw [seek,volumeNames,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    split <;> simp only [Nat.add_mul] at * <;> omega

/-- Replace and inScope traverse the same constructors. A lookup sees the
    shadowing names before the outer dictionary. Charge one extra step for
    each closure, including those that bind an empty pattern. -/
def walkTime (xs : List String) (d : Nat) : E → Nat
  | .v x => 1+d+seek x xs
  | .ref _ b | .obj b => 1+walkTime xs d b
  | .lam p b => 2+nameTime p+(names p).length+walkTime (names p++xs) (d+1) b
  | .ap a b | .cell _ a b => 1+walkTime xs d a+walkTime xs d b
  | _ => 1

def scopePrice (M : Nat) := 5+3*M+(2+M)*M+(1+M)*M

theorem walk_time {x xs d M} (h : volumeNames xs+bytes x ≤ M) (dep : d+nodes x ≤ M) :
    walkTime xs d x ≤ scopePrice M*nodes x := by
  have p : 2+M+(2+M)*M ≤ scopePrice M := by unfold scopePrice;omega
  induction x generalizing d xs with
  | v a =>
    simp only [bytes,nodes,content] at h dep
    have le := Nat.mul_le_mul (show 2+len a ≤ 2+M by unfold len;omega)
      (show volumeNames xs ≤ M by omega)
    have := seek_time a xs
    simp only [walkTime,nodes,Nat.mul_one];omega
  | lam a b ih =>
    simp only [bytes,nodes,content] at h dep
    have u := (names_size a).1;unfold space at u
    have t := (names_size a).2
    have l := ih (d:=d+1) (xs:=names a++xs) (by rw [sumNames,bytes];omega) (by omega)
    have z := Nat.le_trans (name_time (p:=a) (M:=M) (by omega))
      (Nat.mul_le_mul_left _ (by omega : pins a ≤ M))
    have : 2+M+(1+M)*M ≤ scopePrice M := by unfold scopePrice;omega
    rw [walkTime,nodes,Nat.mul_add (scopePrice M),Nat.mul_add (scopePrice M),Nat.mul_one]
    omega
  | ref _ b ih | obj b ih =>
    simp only [bytes,nodes,content] at h dep
    have := ih (xs:=xs) (d:=d) (by rw [bytes];omega) (by omega)
    rw [walkTime,nodes,Nat.mul_add (scopePrice M),Nat.mul_one];omega
  | ap a b ih ik | cell _ a b ih ik =>
    simp only [bytes,nodes,content] at h dep
    have := ih (xs:=xs) (d:=d) (by rw [bytes];omega) (by omega)
    have := ik (xs:=xs) (d:=d) (by rw [bytes];omega) (by omega)
    rw [walkTime,nodes,Nat.mul_add (scopePrice M),Nat.mul_add (scopePrice M),Nat.mul_one];omega
  | _ => simp only [walkTime,nodes,Nat.mul_one];omega

def keyList (bs : Bindings) := bs.map Prod.fst

def sub (d : Dict) (xs : List String) (lvl : Nat) : E → E × Nat
  | .v x => ((d x).getD (.v x),1+lvl+seek x xs)
  | .ref k b =>
    let v := sub d xs lvl b
    (.ref k v.1,1+v.2)
  | .obj b =>
    let v := sub d xs lvl b
    (.obj v.1,1+v.2)
  | .lam p b =>
    let t := names p
    let v := sub (hide t d) (t++xs) (lvl+1) b
    (.lam p v.1,2+nameTime p+t.length+v.2)
  | .cell k a b =>
    let l := sub d xs lvl a
    let r := sub d xs lvl b
    (.cell k l.1 r.1,1+l.2+r.2)
  | .ap a b =>
    let l := sub d xs lvl a
    let r := sub d xs lvl b
    (.ap l.1 r.1,1+l.2+r.2)
  | x => (x,1)

theorem sub_eq (d xs lvl x) : sub d xs lvl x = (replace d x,walkTime xs lvl x) := by
  induction x generalizing d xs lvl <;> simp [sub,replace,walkTime, *]
end Carry.Work
