import SignedWork
import Operations
namespace Carry.Bit
open Bridge
open Depth (bits)

def word (M : Nat) := 3072+4*M

def get (M : Nat) (a : E) (mixed : Bool) : Except String Num.Q × Nat :=
  let p := readNumber M a
  match p.1 with
  | .error msg => (.error msg,p.2)
  | .ok x =>
    if mixed && Num.isInt a then
      let z := binary (2*word M+1100) x
      (z.1,p.2+z.2)
    else (.ok x,p.2)

def fetchPrice (M : Nat) := readPrice M + roundPrice (2*word M+1100)

theorem raw_size {x a M} (size : bytes a ≤ M) (h : Num.number a = .ok x) :
    limbs x ≤ word M := by
  have t := operand_bits (a:=a) (round:=false) (y:=x) (by unfold operand;rw [h];rfl)
  have := digitBound a;unfold bytes at size;unfold word;omega

theorem fetch {a M} (b : Bool) (h : bytes a ≤ M) :
    (get M a b).1 = operand a b ∧ (get M a b).2 ≤ fetchPrice M ∧
      ∀ x, (get M a b).1 = .ok x → limbs x ≤ word M := by
  have s := number_ok h
  suffices r : (get M a b).1 = operand a b ∧ (get M a b).2 ≤ fetchPrice M by
    refine ⟨r.1,r.2,?_⟩
    intro x e
    rw [r.1] at e
    have := operand_bits e;have := digitBound a
    unfold bytes at h;unfold word;omega
  simp only [get,s.1,operand,bind,Except.bind,pure,Except.pure,fetchPrice]
  cases eq : Num.number a with
  | error => exact ⟨rfl,Nat.le_trans s.2 (Nat.le_add_right _ _)⟩
  | ok x =>
    dsimp only
    split
    · have k := raw_size h eq
      have t := binary_ok (x:=x) (w:=2*word M+1100) (by omega)
      exact ⟨t.1,Nat.add_le_add s.2 t.2⟩
    · exact ⟨rfl,Nat.le_trans s.2 (Nat.le_add_right _ _)⟩

/-- Simultaneously budget every numerator, denominator and comparison
    operand used by Num.calculate for this pair of rationals. -/
def products (w : Nat) (x y : Num.Q) : List Int × Nat :=
  let l := signedMul w x.n y.d
  let r := signedMul w y.n x.d
  let plus := signedAdd (w+w) l.1 r.1
  let sub := signedAdd (w+w) l.1 (-r.1)
  let m := signedMul w x.n y.n
  let d := signedMul w x.d y.d
  let a := signedMul w (-x.n) y.d
  let b := signedMul w x.d y.n.natAbs
  ([x.n,-x.n,x.d,y.n,y.d,l.1,r.1,plus.1,sub.1,m.1,d.1,a.1,b.1],
   l.2+r.2+plus.2+sub.2+m.2+d.2+a.2+b.2+10*(w+1))

def productPrice (w : Nat) :=
  6*(1+w*(w+w+2)+2)+2*((w+w+1)+(w+w+2)+(w+w+2)+4)+10*(w+1)

theorem products_ok {x y w} (h : limbs x ≤ w) (g : limbs y ≤ w) :
    (products w x y).1 = intermediate x y ∧ (products w x y).2 = productPrice w := by
  obtain ⟨a,b⟩ := Nat.max_le.mp h
  obtain ⟨c,d⟩ := Nat.max_le.mp g
  have l := Nat.le_trans (Depth.bits_mul x.n y.d) (Nat.add_le_add a d)
  have r := Nat.le_trans (Depth.bits_mul y.n x.d) (Nat.add_le_add c b)
  have e : bits (-x.n) ≤ w := by rw [Depth.bits_neg];exact a
  have f : bits (y.n.natAbs : Int) ≤ w := by simpa [bits] using c
  have z : bits (-(y.n*x.d)) ≤ w+w := by rw [Depth.bits_neg];exact r
  simp only [products,mul_ok a d,mul_ok c b,mul_ok a c,mul_ok b d,mul_ok e d,mul_ok b f,
    sum_ok l r,sum_ok l z,intermediate,Int.sub_eq_add_neg,productPrice,true_and]
  omega

def results (x y : Num.Q) : List Num.Q :=
  let l := x.n*y.d
  let r := y.n*x.d
  let nz := Num.negative x != Num.negative y
  [⟨l+r,x.d*y.d,Num.negative x && Num.negative y⟩,
   ⟨l-r,x.d*y.d,Num.negative x && !Num.negative y⟩,
   ⟨x.n*y.n,x.d*y.d,nz⟩,
   ⟨(if y.n < 0 then -x.n else x.n)*y.d,x.d*y.n.natAbs,nz⟩]

theorem result_size {x y w} (h : limbs x ≤ w) (g : limbs y ≤ w)
    (z : Num.Q) (k : z ∈ results x y) : limbs z ≤ 4*w := by
  have all (i) (e : i ∈ intermediate x y) : bits i ≤ 4*w :=
    Nat.le_trans (intermediate_bits e) (by omega)
  simp only [results,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl <;> simp only [limbs,Int.natCast_mul,Nat.max_le] <;>
    constructor <;> apply all <;> first | (simp [intermediate];done) | (split <;> simp [intermediate])

/-- The given formatter cost can count any internal work on a rounded
    float. Its uniform bound follows from finiteBinary, not an oracle. -/
def outTime (fee : Num.Q → Nat) (w : Nat) (x : Num.Q) :=
  let r := binary (2*w+1100) x
  let extra := match r.1 with | .error _ => 0 | .ok q => fee q
  (writeNat x.n.natAbs).2+r.2+extra+2*w+4

def outPrice (F w : Nat) :=
  ((3+(w+4)*(w+4+4))*w+1)+roundPrice (2*w+1100)+F+2*w+4

def FormatBound (fee : Num.Q → Nat) (F : Nat) :=
  ∀ x y, Num.binary x = .ok y → fee y ≤ F

theorem out_time {fee F w x} (f : FormatBound fee F) (h : limbs x ≤ w) :
    outTime fee w x ≤ outPrice F w := by
  have l : limb x.n.natAbs ≤ w := (Nat.max_le.mp h).1
  have a := binary_ok (x:=x) (w:=2*w+1100) (by omega)
  have c := Nat.le_trans (print_ok x.n.natAbs).2 (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.add_le_add_right l 4) (Nat.add_le_add_right (Nat.add_le_add_right l 4) 4)) 3) l) 1)
  unfold outTime outPrice
  dsimp only
  rw [a.1]
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add c a.2) ?_) _) _
  split
  · exact Nat.zero_le _
  · rename_i e;exact f _ _ e

theorem format_bound (fee : Num.Q → Nat) : ∃ F, FormatBound fee F := finiteBinary fee
#print axioms products_ok
#print axioms out_time
end Carry.Bit
