import ScalarWork
import TextWork
namespace Carry.Bit
open Bridge

def printedInt (n : Int) :=
  let t := writeNat n.natAbs
  if n < 0 then "-" ++ t.1 else t.1

theorem int_matches (n : Int) : printedInt n = toString n := by
  unfold printedInt
  dsimp only
  rw [(print_ok n.natAbs).1]
  cases n with
  | ofNat k => rw [if_neg (by change ¬(k:Int) < 0;omega)];rfl
  | negSucc k => rw [if_pos (by omega)];rfl

def result (w : Nat) (isInt : Bool) (q : Num.Q) : Except String Scalar := do
  if isInt then return ("int",printedInt q.n)
  return ("float",Num.render (← (binary (2*w+1100) q).1))

theorem result_matches {q w} (small : limbs q ≤ w) (b : Bool) :
    result w b q = Num.result b q := by
  have t := (binary_ok (x:=q) (w:=2*w+1100) (by omega)).1
  simp only [result,Num.result,int_matches,t]

/-- The arithmetic branch uses exactly one of the four ratios in results.
    All are charged by both, including when division by zero aborts. -/
def arithmetic (emit : Bool → Num.Q → Except String Scalar)
    (op : String) (integers : Bool) (x y : Num.Q) : Except String Scalar :=
  let neg := Num.negative x != Num.negative y
  match op with
  | "+" => emit integers ⟨x.n*y.d+y.n*x.d,x.d*y.d,Num.negative x && Num.negative y⟩
  | "-" => emit integers ⟨x.n*y.d-y.n*x.d,x.d*y.d,Num.negative x && !Num.negative y⟩
  | "*" => emit integers ⟨x.n*y.n,x.d*y.d,neg⟩
  | _ => if y.n == 0 then .error "division by zero"
    else emit false ⟨(if y.n < 0 then -x.n else x.n)*y.d,x.d*y.n.natAbs,neg⟩

theorem arithmetic_matches {x y w} (sx : limbs x ≤ w) (sy : limbs y ≤ w) (op b) :
    arithmetic (result (4*w)) op b x y = arithmetic Num.result op b x y := by
  unfold arithmetic
  split <;> first | (apply result_matches;apply result_size sx sy;simp [results]) | skip
  split
  · rfl
  · apply result_matches;apply result_size sx sy;simp [results]

/-- Use the actual output of the counted product routine. The fallback
    case is unreachable, as proved by products_ok. -/
def selectResult (w : Nat) (op : String) (ints : Bool) (x y : Num.Q) :
    Except String Scalar :=
  let emit := result (4*w)
  let neg := Num.negative x != Num.negative y
  match (products w x y).1 with
  | [_,_,_,_,_,l,_,plus,sub,mul,den,flip,divisor] =>
    match op with
    | "+" => emit ints ⟨plus,den.toNat,Num.negative x && Num.negative y⟩
    | "-" => emit ints ⟨sub,den.toNat,Num.negative x && !Num.negative y⟩
    | "*" => emit ints ⟨mul,den.toNat,neg⟩
    | _ => if y.n == 0 then .error "division by zero"
      else emit false ⟨if y.n < 0 then flip else l,divisor.toNat,neg⟩
  | _ => .error "bad product vector"

theorem select_ok {x y w} (sx : limbs x ≤ w) (sy : limbs y ≤ w) (op b) :
    selectResult w op b x y = arithmetic Num.result op b x y := by
  rw [← arithmetic_matches sx sy]
  have cast (a b : Nat) : ((a : Int)*b).toNat = a*b := by rw [← Int.natCast_mul];rfl
  have flip : (if y.n < 0 then -x.n*y.d else x.n*y.d) =
      (if y.n < 0 then -x.n else x.n)*y.d := by split <;> rfl
  simp only [selectResult,(products_ok sx sy).1,intermediate,cast,flip,arithmetic]

def orderNumbers (w : Nat) (x y : Num.Q) :=
  match (products w x y).1 with
  | _::_::_::_::_::l::r::_ => compare l r
  | _ => .eq

theorem order_ok {x y w} (sx : limbs x ≤ w) (sy : limbs y ≤ w) :
    orderNumbers w x y = compare (x.n*y.d) (y.n*x.d) := by
  rw [orderNumbers,(products_ok sx sy).1]
  rfl

def orderStrings (x y : String) : Ordering :=
  let t := Work.lex x.data y.data
  if t.2.1 then .lt else if t.1 then .eq else .gt

theorem order_strings (x y : String) :
    orderStrings x y = compare x y ∧ (Work.lex x.data y.data).2.2 ≤
      1+x.utf8ByteSize := by
  have h := Work.lex_ok x.data y.data
  refine ⟨?_,Nat.le_trans h.2.2 (Nat.add_le_add_left (chars x) 1)⟩
  change orderStrings x y = if x < y then Ordering.lt else if x = y then .eq else .gt
  have e : x.data = y.data ↔ x = y := by cases x; cases y; simp
  simp only [orderStrings,h.1,h.2.1,decide_eq_true_eq,String.lt_iff,e]

def convert (w : Nat) (flag : Bool) (x : Num.Q) : Except String Num.Q :=
  if flag then (binary (2*w+1100) x).1 else .ok x

theorem convert_ok {x w} (le : limbs x ≤ w) (lo : 3072 ≤ w) (flag) :
    convert w flag x = (if flag then Num.binary x else .ok x) ∧
    ∀ y, convert w flag x = .ok y → limbs y ≤ w := by
  unfold convert
  rw [(binary_ok (x:=x) (w:=2*w+1100) (by omega)).1]
  refine ⟨rfl,?_⟩
  intro y h;split at h
  · exact Nat.le_trans (floatBits (range h)) lo
  · cases h;exact le

def calculate (M : Nat) (op : String) (a b : E) : Except String Scalar := do
  if let (.lit "str" x,.lit "str" y) := (a,b) then return ← Num.cmp op (orderStrings x y)
  let x ← (readNumber M a).1
  let y ← (readNumber M b).1
  let integers := Num.isInt a && Num.isInt b
  if !["+", "-", "*", "/"].contains op then
    return ← Num.cmp op (orderNumbers (word M) x y)
  let x ← convert (word M) (!integers && Num.isInt a) x
  let y ← convert (word M) (!integers && Num.isInt b) y
  selectResult (word M) op integers x y

theorem calculate_matches {a b M} (sa : bytes a ≤ M) (sb : bytes b ≤ M) (op : String) :
    calculate M op a b = Num.calculate op a b := by
  have z : 3072 ≤ word M := by unfold word;omega
  simp only [calculate,Num.calculate,(order_strings _ _).1,(number_ok sa).1,(number_ok sb).1,bind,Except.bind,pure,Except.pure]
  generalize (a,b) = pair
  split
  · rfl
  rename_i ne
  symm
  split
  · exact False.elim (ne _ _ rfl)
  symm
  cases ea : Num.number a <;> try rfl
  cases eb : Num.number b <;> try rfl
  rename_i x y
  dsimp only
  split
  · rw [order_ok (raw_size sa ea) (raw_size sb eb)]
  have la := convert_ok (raw_size sa ea) z (!(Num.isInt a && Num.isInt b) && Num.isInt a)
  have lb := convert_ok (raw_size sb eb) z (!(Num.isInt a && Num.isInt b) && Num.isInt b)
  let l := !(Num.isInt a && Num.isInt b) && Num.isInt a
  let r := !(Num.isInt a && Num.isInt b) && Num.isInt b
  have aux : (do
      let u ← convert (word M) l x
      let v ← convert (word M) r y
      selectResult (word M) op (Num.isInt a && Num.isInt b) u v) =
      (do
      let u ← convert (word M) l x
      let v ← convert (word M) r y
      arithmetic Num.result op (Num.isInt a && Num.isInt b) u v) := by
    cases ha : convert (word M) l x <;> cases hb : convert (word M) r y <;> try rfl
    exact select_ok (la.2 _ ha) (lb.2 _ hb) _ _
  refine Eq.trans aux ?_
  unfold l r
  rw [la.1,lb.1]
  by_cases f : (!(Num.isInt a && Num.isInt b) && Num.isInt a) = true <;>
    by_cases g : (!(Num.isInt a && Num.isInt b) && Num.isInt b) = true <;>
    simp only [f,g,if_true,if_false,bind,Except.bind] <;>
    cases Num.binary x <;> cases Num.binary y <;> rfl
#print axioms calculate_matches

def scalar (M : Nat) (op : String) (a : E) : Except String Scalar := do
  match op,a with
  | "Not", .lit "bool" s => return scalarBool (s == "false")
  | "neg", t =>
    let x ← (readNumber M t).1
    result (word M) (Num.isInt t) ⟨-x.n,x.d,!Num.negative x⟩
  | "==", .cell none x (.cell none y .nil) => return scalarBool (Work.equal x y).1
  | "!=", .cell none x (.cell none y .nil) => return scalarBool (!(Work.equal x y).1)
  | name, .cell none x (.cell none y .nil) => calculate M name x y
  | _,_ => throw ("invalid argument to " ++ op)

theorem scalar_matches {a M} (size : bytes a ≤ M) (op : String) :
    scalar M op a = scalarEval op a := by
  unfold scalar;split
  · rfl
  · rw [(number_ok size).1,scalarEval.eq_2]
    cases h : Num.number a with
    | error => rfl
    | ok x =>
      have k := raw_size size h
      exact result_matches (q:=⟨-x.n,x.d,!Num.negative x⟩) (w:=word M)
        (by simpa [limbs,Depth.bits_neg] using k) _
  · rw [Work.cellSize,Work.cellSize] at size
    rw [(Work.equal_correct (M:=M) (x:=_) (y:=_) (by omega)).1]
    rfl
  · rw [Work.cellSize,Work.cellSize] at size
    rw [(Work.equal_correct (M:=M) (x:=_) (y:=_) (by omega)).1]
    rfl
  · rw [Work.cellSize,Work.cellSize] at size
    rw [scalarEval.eq_5]
    · exact calculate_matches (by omega) (by omega) _
    all_goals intros;subst_vars;simp_all
  · rw [scalarEval.eq_6]
    all_goals first | rfl | assumption

theorem scalar_implementation {fee F M a} (h : FormatBound fee F) (op : String)
    (size : bytes (.ap (.fn op) a) ≤ M) :
    scalar M op a = scalarEval op a ∧
    scalarTime fee M (.ap (.fn op) a) + Work.dataTime a ≤
      scalarPrice F M + Work.dataPrice M := by
  have le : bytes a ≤ M := by rw [Work.apSize] at size;omega
  exact ⟨scalar_matches le op,Nat.add_le_add (scalar_time h size) (Work.data_time le)⟩
#print axioms scalar_implementation
end Carry.Bit
