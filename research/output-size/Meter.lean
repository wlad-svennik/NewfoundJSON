import Footprint
import GateSize
namespace Wire.Cost
open Bridge Native

/-- The meter receives ordinary linked syntax, never a schema or a cost
    estimate. None records exhausted recursion depth, distinct from a
    counted language error. -/
structure R where
  work : Nat
  result : Option (Except String E)

def give (v : E) : R := ⟨0, some (.ok v)⟩
def fail (s : String) : R := ⟨0, some (.error s)⟩
def pay (n : Nat) (r : R) : R := {r with work := n + r.work}
def next (r : R) (f : E → R) : R :=
  match r.result with
  | some (.ok a) => pay r.work (f a)
  | _ => r

/-- A successful receipt must satisfy the postcondition. Errors must
    respect the same charge bound. Exhaustion never counts as success. -/
def Within (P : E → Prop) (n : Nat) (r : R) : Prop :=
  r.work ≤ n ∧ match r.result with
  | none => False
  | some (.error _) => True
  | some (.ok x) => P x

theorem ret {P : E → Prop} {n x} (h : P x) : Within P n (give x) :=
  ⟨Nat.zero_le _,h⟩
theorem err {P n s} : Within P n (fail s) := ⟨Nat.zero_le _, trivial⟩
theorem Within.mono {P Q : E → Prop} {n m r} (w : Within P n r) (le : n ≤ m)
    (f : ∀ x, P x → Q x) : Within Q m r := by
  refine ⟨Nat.le_trans w.1 le,?_⟩
  have h := w.2
  split at h <;> simp_all only <;> first | trivial | exact f _ h

theorem Within.weaken {P n m r} (w : Within P n r) (le : n ≤ m) : Within P m r :=
  w.mono le (fun _ p => p)

theorem charge {P n m i r} (le : i ≤ m) (w : Within P n r) :
    Within P (m+n) (pay i r) := ⟨Nat.add_le_add le w.1, w.2⟩

theorem bind_ok {P Q : E → Prop} {n m r f} (w : Within P n r)
    (h : ∀ x, P x → Within Q m (f x)) : Within Q (n+m) (next r f) := by
  have a := w.2
  unfold next; split
  · rename_i x e
    rw [e] at a
    exact charge w.1 (h x a)
  · rename_i bad
    refine ⟨Nat.le_trans w.1 (Nat.le_add_right ..),?_⟩
    cases e : r.result with
    | none => rw [e] at a; contradiction
    | some z =>
      cases z with
      | error => trivial
      | ok => exact (bad _ e).elim

abbrev Runner := E → R

def bindBody (go : Runner) (p : P) (b x : E) : R :=
  pay (nodes b + nodes x) <|
    match bindArgs p x with
    | some bs => go (replace (dict bs) b)
    | none => fail "pattern mismatch or impure argument to low binder"

def lookup (go : Runner) (fs : E) (fb : Fallback) (x : E) : R :=
  pay (slots fs) <|
    match asFields fs with
    | none => fail "invalid table"
    | some t =>
      match keyLookup t.val x with
      | some v => give v
      | none =>
        match fb with
        | none => fail "missing key or non-string argument to object"
        | some (p,b) => bindBody go p b x

/-- List spines are charged one unit per entry plus one terminator.
    Work stops immediately on the first failing callback. -/
def loop (go : Runner) (g : E) : List E → R
  | [] => pay 1 (give .nil)
  | x::xs => pay 1 (next (go (.ap g x)) fun y =>
      next (loop go g xs) fun ys => give (.cell none y ys))

def mapped (go : Runner) (g x : E) : R :=
  match asArray x with
  | none => fail "Map expects an array"
  | some z => loop go g z.val

/-- Apply exactly the native mask, charging one extra event per item
    after all predicates have returned. -/
def applyMask (xs : List E) (flags : E) : R :=
  pay xs.length <|
    match asArray flags with
    | none => fail "expected predicate results"
    | some bs =>
      match Bridge.select xs bs.val with
      | none => fail "Filter predicate must return a boolean"
      | some ys => give (arr ys.val)

def filtered (go : Runner) (g x : E) : R :=
  match asArray x with
  | none => fail "Filter expects an array"
  | some z => next (loop go g z.val) (applyMask z.val)

/-- The checked fragment admits a function body with a data accumulator.
    Charge the loop and the invocation separately from substitution. -/
def reduceItems (go : Runner) (p : P) (e a : E) : List E → R
  | [] => pay 1 (give a)
  | x::xs => pay 2 (next (bindBody go p e (arr [a,x])) fun b =>
      reduceItems go p e b xs)

def folded (go : Runner) (p : P) (e x : E) : R :=
  if pureJSON x then
    match foldArgs x with
    | some z => reduceItems go p e z.val.1 z.val.2
    | none => fail "Fold expects [seed, array]"
  else fail "checked Fold requires JSON data"

/-- Pay for the whole argument and one copy of the quoted separator per
    slot. This also covers malformed elements and an unused last separator. -/
def separatorCharge : E → Nat
  | .cell none sep (.cell none parts .nil) => slots parts * measure sep
  | _ => 0

def primFee (op : String) (x : E) : Nat :=
  if op = "Merge" then nodes x * nodes x
  else if op = "Join" then measure x + separatorCharge x
  else measure x

/-- Run strict primitives through their ordinary native implementation. -/
def prim (op : String) (x : E) : R :=
  pay (primFee op x) <|
    if op ∈ controlOps then fail "unsupported primitive"
    else match Native.primitive op x (fun _ _ => .error "unexpected callback") with
    | .ok v => give v.val
    | .error s => fail s

def dispatch (go : Runner) (g x : E) : R :=
  match g with
  | .lam p b => bindBody go p b x
  | .obj fs => lookup go fs none x
  | .cell none (.obj fs) (.lam p b) => lookup go fs (some (p,b)) x
  | .ap (.fn "Map") f => mapped go f x
  | .fn "Map" => if callable x then give (.ap (.fn "Map") x) else fail "Map expects a function or object"
  | .ap (.fn "Fold") (.lam p b) => folded go p b x
  | .fn "Fold" => if callable x then give (.ap (.fn "Fold") x) else fail "Fold expects a callback"
  | .ap (.fn "Filter") f => filtered go f x
  | .fn "Filter" => if callable x then give (.ap (.fn "Filter") x) else fail "Filter expects a callback"
  | .fn op => prim op x
  | _ => fail "expected a function or object"

def choose (go : Runner) (a : E) : R :=
  match a with
  | .cell none c (.cell none x (.cell none y .nil)) =>
    next (go c) fun v =>
      match v with
      | .lit "bool" "true" => go x
      | .lit "bool" "false" => go y
      | _ => fail "expected a boolean"
  | _ => fail "If expects three arguments"

def chooseLogic (go : Runner) (isOr : Bool) (a : E) : R :=
  match a with
  | .cell none x (.cell none y .nil) =>
    next (go x) fun u =>
      match u with
      | .lit "bool" "true" =>
        if isOr then give (boolLit true)
        else next (go y) fun v =>
          match v with
          | .lit "bool" "true" => give (boolLit true)
          | .lit "bool" "false" => give (boolLit false)
          | _ => fail "expected a boolean"
      | .lit "bool" "false" =>
        if !isOr then give (boolLit false)
        else next (go y) fun v =>
          match v with
          | .lit "bool" "true" => give (boolLit true)
          | .lit "bool" "false" => give (boolLit false)
          | _ => fail "expected a boolean"
      | _ => fail "expected a boolean"
  | _ => fail "And/Or expects two arguments"

def invoke (go : Runner) (g a : E) (arg : Unit → R) : R :=
  pay 1 <| match g with
    | .fn "If" => choose go a
    | .fn "And" => chooseLogic go false a
    | .fn "Or" => chooseLogic go true a
    | _ => next (arg ()) (dispatch go g)

/-- Structural recursion walks the native AST. Only calls into computed
    bodies, branches and Map callbacks require another depth level. -/
def tree (go : Runner) : E → R
  | .v x | .g x => pay 1 (fail ("unbound variable " ++ x))
  | .ref _ t => pay 1 (tree go t)
  | .obj t => pay 1 (next (tree go t) fun x => give (.obj x))
  | .cell k a b => pay 1 (next (tree go a) fun x =>
      next (tree go b) fun y => give (.cell k x y))
  | .ap f a => pay 1 (next (tree go f) fun g => invoke go g a (fun _ => tree go a))
  | e => pay 1 (give e)

def eval : Nat → Runner
  | 0 => fun _ => ⟨0,none⟩
  | m+1 => tree (eval m)

def execute (go : Runner) (δ : Defs) : Bindings → E → R
  | [], t => go (link δ t)
  | (name,e)::ds, t => next (go (link δ e)) fun x => execute go (save δ name x) ds t

def run (fuel : Nat) (input : E) (ds : Bindings) (t : E) :=
  execute (eval fuel) emptyDefs (("INPUT",input)::ds) t
end Wire.Cost
