import RuleTime

namespace Carry.Gen
open Depth

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::as =>
    let l := unique as
    if a ∈ l then l else a::l

def ids {α : Type} [DecidableEq α] (s : DB) (k : Rel) (f : Fact → α) :=
  unique ((s.filter fun r => r.rel == k).map f)
def slots (s : DB) (i : Nat) :=
  (s.filter fun r => r.rel == .capture && r.x.site == i).map fun r => r.index.natAbs

/-- Only project actual rows. An empty answer still records a demanded call. -/
def pack (s : DB) (width d keyMax : Nat) : Evidence where
  n := width
  d := d
  keys := List.range (keyMax+1)
  res := (ids s .res (fun r => (r.x.site,r.x.h))).map fun k => (k,readPort s (result k.1 k.2))
  kids := (ids s .kid (fun r => (r.x,r.index.natAbs))).map fun k => (k,readPort s (field k.1 k.2))
  answers := (ids s .call (fun r => (r.x,r.y))).map fun k => (k,readPort s (reply k.1 k.2))
  copies := ids s .copy (fun r => (r.x,r.index))
  merges := ids s .merge (fun r => (r.x,r.y))
  free := (ids s .capture (fun r => r.x.site)).map fun i => (i,slots s i)
  root := readPort s (result 0 [])

open Bridge (P Bindings)

/-- Top-level bindings become ordinary applications with distinct sites. -/
def wrap : Bindings → Bridge.E → Bridge.E
  | [],x => x
  | (z,y)::ds,x => .ap (.lam (.hi z) (wrap ds x)) y
def keys : Bridge.E → List String
  | .cell k x y => k.toList ++ keys x ++ keys y
  | .ap x y => keys x ++ keys y
  | .lam _ x | .obj x => keys x
  | _ => []
def arity : P → Nat
  | .cons _ q => 1+arity q
  | _ => 0
def pattern : P → Bool → Nat → Pattern
  | .hi x,_,_ | .lo x,_,_ => .name x
  | .nil,row,_ => if row then .endp else .tuple 0 .endp
  | .cons p q,row,i =>
    let r := Pattern.next i (pattern p false 0) (pattern q true (i+1))
    if row then r else .tuple (1+arity q) r

def widthOf : Bridge.E → Nat
  | .cell _ _ r => 1+widthOf r
  | _ => 0
def fallback : Expr → Expr → Expr
  | .cell i x y,z => .cell i x (fallback y z)
  | _,z => .cell 0 z .nil

def frame (i k w : Nat) (row : Bool) (a b : Expr) : Expr :=
  if row then .cell k a b else
    match a,b with
    | .obj _ fs,.lam j p x => .obj i (fallback fs (.lam j p x))
    | _,_ => .array i w (.cell k a b)
def applyOp (light : Bool) (i : Nat) (op : String) (a b : Expr) : Expr :=
  if op == "==" || op == "!=" || (light && (op == "+" || op == "-" || op == "/")) then .app i a b
  else if op = "neg" then .arith i b (.atom (i+1) 0)
  else if Bin op then
    match b with
    | .array _ _ (.cell _ x (.cell _ y .nil)) => .arith i x y
    | _ => .app i a b
  else .app i a b
def opName : Bridge.E → String
  | .fn op => op
  | _ => ""

/-- Two already checked encodings are available for sums and differences.
    In mixed programs, prefer rank-preserving arithmetic for input factors.
    This choice is a proposal only. The gate rechecks every operand and
    never admits a product through the fresh scalar rule. -/
inductive Arithmetic where
  | ranked
  | additive
  | mixed (state : List String) (argument : Option Bridge.E)

open Bridge (names) in
def readsState (state : List String) : Bridge.E → Bool
  | .v x | .g x | .ref x _ => state.contains x
  | .cell _ a b | .ap a b => readsState state a || readsState state b
  | .obj x => readsState state x
  | .lam p b => readsState (state.filter fun x => !(names p).contains x) b
  | _ => false

/-- A let is an immediate lambda application. Follow the corresponding
    components separately when a literal tuple is destructured. -/
def aliases (state : List String) : P → Bridge.E → List String
  | .cons p ps, .cell none a rest => aliases state p a ++ aliases state ps rest
  | p, a => if readsState state a then Bridge.names p else []

def Arithmetic.function (mode : Arithmetic) (f a : Bridge.E) :=
  match mode, f with
  | .mixed state _, .lam _ _ => Arithmetic.mixed state (some a)
  | _, _ => mode

def Arithmetic.enter (mode : Arithmetic) (p : P) : Arithmetic :=
  match mode with
  | .mixed state arg =>
    let outer := state.filter fun x => !(Bridge.names p).contains x
    let localState := match arg, p with
      | some a, _ => if state.isEmpty then [] else aliases state p a
      | none, .cons acc (.cons _ .nil) => Bridge.names acc
      | _, _ => []
    .mixed (localState ++ outer) none
  | m => m

def Arithmetic.fresh (mode : Arithmetic) (op : String) (a : Bridge.E) : Bool :=
  match mode with
  | .ranked => false
  | .additive => true
  | .mixed state _ =>
    (op == "+" || op == "-" || op == "/") && !state.isEmpty && readsState state a

/-- The hint only selects a representation for additive operations.
    Products of ordinary binary arguments always retain their ranks. -/
theorem product_ranked (mode : Arithmetic) (args : Bridge.E) (i f j w k x l y) :
    applyOp (mode.fresh "*" args) i "*" f (.array j w (.cell k x (.cell l y .nil))) =
      .arith i x y := by
  cases mode <;> rfl

theorem independent_ranked {state : List String} {args : Bridge.E}
    (h : readsState state args = false) (op : String) (i f a) :
    applyOp ((Arithmetic.mixed state none).fresh op args) i op f a =
      applyOp false i op f a := by
  simp [Arithmetic.fresh,h]

def containsOp (op : String) : Bridge.E → Bool
  | .fn o => o == op
  | .ap f a | .cell _ f a => containsOp op f || containsOp op a
  | .ref _ x | .obj x | .lam _ x => containsOp op x
  | _ => false

def arithmetic (x : Bridge.E) : Arithmetic :=
  if !containsOp "Fold" x then .ranked
  else if containsOp "*" x then .mixed [] none else .additive

/-- The numbering reserves a disjoint interval per native subtree.
    Four bits per decimal digit conservatively covers integer literals. -/
def translate (mode : Arithmetic) (ks : List String) : Bridge.E → Nat → Bool → Nat → Expr
  | .v x,i,_,_ | .g x,i,_,_ => .var i x
  | .ref x _,i,_,_ => .var i x
  | .lit k s,i,_,_ => .atom i (if k = "int" then 4*s.utf8ByteSize else 0)
  | .fn o,i,_,_ => .prim i (cat o)
  | .lam p b,i,_,_ => .lam i (pattern p false 0) (translate (mode.enter p) ks b (i+1) false 0)
  | .ap f a,i,_,_ => applyOp (mode.fresh (opName f) a) i (opName f) (translate (mode.function f a) ks f (i+1) false 0)
      (translate mode ks a (i+1+nodes f) false 0)
  | .nil,i,row,_ => if row then .nil else .array i 0 .nil
  | .obj xs,i,_,_ => .obj i (translate mode ks xs (i+1) true 0)
  | .cell k a b,i,row,j =>
    let key := match k with | some z => ks.idxOf z+1 | none => j
    frame i key (1+widthOf b) row (translate mode ks a (i+1) false 0)
      (translate mode ks b (i+1+nodes a) true (j+1))

def convert (ks : List String) (x : Bridge.E) :=
  translate (arithmetic x) ks x

def domain (n : Nat) := 8*(n+1)
def proposeTree (src : String) (d : Nat) (x : Bridge.E) : Request × Nat :=
  let ks := keys x
  let e := convert ks x 1 false 0
  let m := domain (bytes x)
  let r := saturate m d (rules e.lower m)
  let ev := pack (r.1.getD []) e.lower.size d (nodes x)
  (⟨src,ks,e,d,ev⟩,r.2)

def propose (src : String) (d : Nat) : Option Request := do
  let (ds,x) ← (Native.Text.parse src).toOption
  return (proposeTree src d (wrap ds x)).1

/-- In-memory pipeline. There is no Python producer or JSON adapter here. -/
def generate (src : String) (d : Nat) : Option Request := do
  let r ← propose src d
  if (Front.validate r).isSome then some r else none

def run (src : String) (d : Nat) : Option (Except String Bridge.E) := do
  let r ← propose src d
  runChecked r.keys r.text r.source r.depth r.evidence

end Carry.Gen
