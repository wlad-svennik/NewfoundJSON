import SortWork
namespace Carry.Work
open Bridge

def normalize : E → E × Nat
  | .obj xs =>
    let v := normalize xs
    let ps := unpack v.1
    let ys := plainDict ps
    let zs := ys.mergeSort before
    (.obj (fields zs), 2+ps.length+dictTime [] ps+sortTime ys+zs.length+v.2)
  | .cell k x y =>
    let a := normalize x
    let b := normalize y
    (.cell k a.1 b.1,1+a.2+b.2)
  | t => (canon t,1+bytes t)

def canonPrice (M : Nat) := 10+4*M+(2+(2+M)*M)*M+sortPrice M
theorem objSize (x) : bytes (.obj x) = 1+bytes x := by simp [bytes,content,nodes,Nat.add_assoc]
theorem cellSize (k x y) : bytes (.cell k x y) = 1+keyWidth k+bytes x+bytes y := by
  simp only [bytes,content,nodes];omega

theorem normalized {x M} (h : bytes x ≤ M) :
    (normalize x).1 = canon x ∧ bytes (normalize x).1 ≤ bytes x ∧
    (normalize x).2 ≤ canonPrice M*nodes x := by
  have big : 1+M ≤ canonPrice M := by unfold canonPrice;omega
  induction x using canon.induct with
  | case1 xs ih =>
    rw [objSize] at h
    obtain ⟨eq,u,c⟩ := ih (by omega)
    have a := unpackWeight (normalize xs).1
    have b := count (unpack (normalize xs).1)
    obtain ⟨_,d,g⟩ := plain (unpack (normalize xs).1) M (by omega)
    have := count (plainDict (unpack (normalize xs).1))
    obtain ⟨same,st⟩ := sorted (xs:=plainDict (unpack (normalize xs).1)) (M:=M) (by omega)
    have := Nat.mul_le_mul_left (2+(2+M)*M) (show (unpack (normalize xs).1).length ≤ M by omega)
    rw [normalize.eq_1]
    dsimp only
    refine ⟨by rw [eq];rfl,?_,?_⟩
    · rw [objSize,objSize,rows,same];omega
    · rw [nodes,Nat.mul_add (canonPrice M),Nat.mul_one,List.length_mergeSort]
      unfold canonPrice at *
      omega
  | case2 k x y ih ik =>
    rw [cellSize] at h
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨d,f,g⟩ := ik (by omega)
    rw [normalize.eq_2];dsimp only
    refine ⟨by rw [a,d];rfl,?_,?_⟩
    · rw [cellSize,cellSize];omega
    · rw [nodes,Nat.mul_add (canonPrice M),Nat.mul_add (canonPrice M),Nat.mul_one];omega
  | case3 =>
    refine ⟨rfl,?_,?_⟩
    · change 9 ≤ 10;decide
    · exact Nat.le_trans (Nat.add_le_add_left h 1) (by change 1+M ≤ canonPrice M*1;omega)
  | case4 t h1 h2 h3 =>
    rw [normalize.eq_3 t h1 h2]
    dsimp only
    rw [canon.eq_4 t h1 h2 h3]
    have p : 0 < nodes t := by cases t <;> simp [nodes] <;> omega
    exact ⟨rfl,Nat.le_refl _, Nat.le_trans (by omega : 1+bytes t ≤ canonPrice M)
      (Nat.le_mul_of_pos_right _ p)⟩

/-- Full structural comparison covers both sides even after an early mismatch. -/
def equal (x y : E) : Bool × Nat :=
  let a := normalize x
  let b := normalize y
  (a.1 == b.1,1+bytes a.1+bytes b.1+a.2+b.2)

theorem equal_correct {x y M} (h : bytes x+bytes y ≤ M) :
    (equal x y).1 = (canon x == canon y) ∧
    (equal x y).2 ≤ 1+M+canonPrice M*M := by
  obtain ⟨a,b,c⟩ := normalized (x:=x) (M:=M) (by omega)
  obtain ⟨d,e,f⟩ := normalized (x:=y) (M:=M) (by omega)
  have z := Nat.mul_le_mul_left (canonPrice M)
    (by unfold bytes at h;omega : nodes x+nodes y ≤ M)
  rw [Nat.mul_add] at z
  unfold equal;dsimp only
  exact ⟨by rw [a,d],by omega⟩
#print axioms equal_correct
end Carry.Work
