import Audit

/- The named, parsed syntax. Every name use has a source position.
   A global definition is an application of a synthetic, binding lambda
   to the definition. Lists use a binary spine so the same structural
   induction handles flat arrays, keyed fields and tuple patterns. -/
namespace Depth

inductive Pattern where
  | name (x : String)
  | tuple (width : Nat) (children : Pattern)
  | endp
  | next (i : Nat) (p ps : Pattern)
  deriving Repr

inductive Expr where
  | var (i : Nat) (x : String)
  | atom (i bits : Nat)
  | prim (i : Nat) (op : K)
  | lam (i : Nat) (p : Pattern) (body : Expr)
  | app (i : Nat) (f a : Expr)
  | arith (i : Nat) (a b : Expr)
  | array (i w : Nat) (xs : Expr)
  | obj (i : Nat) (xs : Expr)
  | cell (key : Nat) (item rest : Expr)
  | nil
  deriving Repr

def Expr.site : Expr → Nat
  | .var i _ | .atom i _ | .prim i _ | .lam i _ _ | .app i _ _ | .arith i _ _
  | .array i _ _ | .obj i _ => i
  | _ => 0

abbrev Uses := List (String × Nat)
def Pattern.names : Pattern → List String
  | .name x => [x]
  | .tuple _ ps => ps.names
  | .endp => []
  | .next _ p ps => p.names ++ ps.names

def Pattern.bind (u : Uses) : Pattern → Pat
  | .name x => .bind ((u.filter (fun p => p.1 == x)).map Prod.snd)
  | .tuple w ps => .tuple w (ps.bind u)
  | .endp => .endp
  | .next i p ps => .next i (p.bind u) (ps.bind u)

def minusNames (u : Uses) (p : Pattern) : Uses :=
  u.filter fun v => !(p.names.contains v.1)

def Expr.uses : Expr → Uses
  | .var i x => [(x,i)]
  | .lam _ p b => minusNames b.uses p
  | .app _ a b | .arith _ a b | .cell _ a b => a.uses ++ b.uses
  | .array _ _ xs | .obj _ xs => xs.uses
  | _ => []

def captures : Uses → E
  | [] => .nil
  | (_,i)::us => .pair i (.hole i) (captures us)

def Expr.skeleton : Expr → E
  | .var i _ => .hole i
  | .atom _ b => .node (sc 0) b .nil
  | .prim i k => .node ⟨k,i,[],0⟩ 0 .nil
  | .lam i p b => .node ⟨.lam,i,[],b.skeleton.units⟩ 0 (captures (minusNames b.uses p))
  | .app _ f a => .app f.site a.site [] f.skeleton a.skeleton
  | .arith _ a b => .arith a.site b.site [] a.skeleton b.skeleton
  | .array i w xs => .node ⟨.arr,i,[],w⟩ 0 xs.skeleton
  | .obj i xs => .node ⟨.obj,i,[],0⟩ 0 xs.skeleton
  | .cell k a b => .pair k a.skeleton b.skeleton
  | .nil => .nil

def Expr.functions : Expr → List (Nat × Code)
  | .lam i p b => (i,⟨p.bind b.uses, b.skeleton, b.site⟩) :: b.functions
  | .app _ a b | .arith _ a b | .cell _ a b => a.functions ++ b.functions
  | .array _ _ xs | .obj _ xs => xs.functions
  | _ => []

def Expr.lower (e : Expr) : Source := ⟨e.skeleton,e.functions⟩

def Pattern.size : Pattern → Nat
  | .tuple _ ps => 1+ps.size
  | .next _ p ps => 1+p.size+ps.size
  | _ => 1

def Expr.size : Expr → Nat
  | .atom _ bits => 1 + bits
  | .lam _ p b => 1+p.size+b.size
  | .app _ a b | .arith _ a b | .cell _ a b => 1+a.size+b.size
  | .array _ _ xs | .obj _ xs => 1+xs.size
  | _ => 1

def Expr.positions : Expr → List Nat
  | .var i _ | .atom i _ | .prim i _ => [i]
  | .lam i _ b => i :: b.positions
  | .app _ a b | .arith _ a b | .cell _ a b => a.positions ++ b.positions
  | .array i _ xs | .obj i xs => i :: xs.positions
  | _ => []

def Expr.wf : Expr → Bool
  | .lam _ p b => decide p.names.Nodup && b.wf
  | .prim _ k => decide (k ∈ [K.cond,K.map,K.fold,K.filter,K.merge,K.test])
  | .app _ a b | .arith _ a b | .cell _ a b => a.wf && b.wf
  | .array _ _ xs | .obj _ xs => xs.wf
  | _ => true

/-- Resolve binders ourselves, checking site identity rather than trusting
    a list of formal occurrences or captured values from the producer. -/
def check (e : Expr) (d : Nat) (ev : Evidence) : Bool :=
  e.uses.isEmpty && decide e.positions.Nodup && e.wf && (Fast.verify e.lower d ev).ok

theorem extract {e d ev} (h : check e d ev = true) : verify e.lower d ev = true :=
  by rw [← Fast.verify_eq];exact (Bool.and_eq_true_iff.mp h).2

end Depth
