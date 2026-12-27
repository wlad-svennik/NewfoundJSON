import Main
namespace Clock
open Bridge NewfoundJSON NewfoundJSON.Language
open Native (Frame arrayLoop asArray asFields asTable)

inductive Count (α : Type) where
  | done (ticks : List E) (v : α)
  | fail (ticks : List E) (e : String)

namespace Count
variable {α β : Type}

def ok (a : α) : Count α := .done [] a
def error (s : String) : Count α := .fail [] s

def add (k : List E) : Count α → Count α
  | .done n v => .done (k++n) v
  | .fail n e => .fail (k++n) e

def seq (x : Count α) (f : α → Count β) : Count β :=
  match x with
  | .fail n e => .fail n e
  | .done n a => add n (f a)

instance : Monad Count where
  pure := ok
  bind := seq

def erase : Count α → Except String α
  | .done _ v => .ok v
  | .fail _ s => .error s
end Count

abbrev Result (e : E) := Count {v : E // Run .eval e v}
abbrev Reply (f a : E) := Count {v : E // Run .call (.ap f a) v}
abbrev Next (f a : E) := ∀ c, Dispatch f a c → Result c
abbrev Child (e : E) := ∀ c, Calls e c → Result c

/-- Both ordinary array evaluation and Map use the same tail-recursive
    loop. The callback is fixed. The changing membership and prefix proofs
    disappear during compilation. -/
def walk (f : E → E) {all : List E} (go : ∀ x, x ∈ all → Result (f x))
    (xs acc : List E) (sub : xs ⊆ all)
    (inv : ∀ vs, Run .eval (arr (xs.map f)) (arr vs) →
      Run .eval (arr (all.map f)) (arr (acc.reverse ++ vs))) :
    Count {ys : List E // Run .eval (arr (all.map f)) (arr ys)} :=
  match xs with
  | [] => .ok ⟨acc.reverse, by simpa using inv [] .nil⟩
  | x::tail => do
    let ⟨v,h⟩ ← go x (sub (.head _))
    walk f go tail (v::acc) (fun _ hy => sub (.tail _ hy)) (by
      intro vs r
      simpa using inv (v::vs) (.cell h r))

def mapItems (f : E → E) (xs : List E) (go : ∀ x, x ∈ xs → Result (f x)) :
    Count {ys : List E // Run .eval (arr (xs.map f)) (arr ys)} :=
  walk f go xs [] (fun _ h => h) (fun _ h => h)

def plainArray (xs : List E) (go : Child (arr xs)) : Result (arr xs) := do
  let ⟨ys,h⟩ ← mapItems id xs (fun x hx => go x (.arrayItem hx))
  return ⟨arr ys, by simpa using h⟩

def readBool {e} (v : Result e) : Count {b : Bool // Run .eval e (boolLit b)} := do
  match ← v with
  | ⟨.lit "bool" "true",h⟩ => return ⟨true,h⟩
  | ⟨.lit "bool" "false",h⟩ => return ⟨false,h⟩
  | _ => Count.error "expected a boolean"

def choose (c t e : E) (go : Next (.fn "If") (arr [c,t,e])) :
    Reply (.fn "If") (arr [c,t,e]) := do
  match ← readBool (go c (.branch (by simp) (.head _))) with
  | ⟨true,h⟩ =>
    let ⟨v,r⟩ ← go t (.branch (by simp) (.tail _ (.head _)))
    return ⟨v,.branchT h r⟩
  | ⟨false,h⟩ =>
    let ⟨v,r⟩ ← go e (.branch (by simp) (.tail _ (.tail _ (.head _))))
    return ⟨v,.branchF h r⟩

def logic (op : String) (hop : op ∈ ["And","Or"]) (a b : E)
    (go : Next (.fn op) (arr [a,b])) : Reply (.fn op) (arr [a,b]) := do
  let ⟨flag,h⟩ ← readBool (go a (.branch (.tail _ hop) (.head _)))
  if hstop : flag = (op == "Or") then
    return ⟨boolLit flag,.short hop hstop h⟩
  else
    have more : flag = (op == "And") := by
      simp at hop
      rcases hop with rfl | rfl <;> cases flag <;> first | rfl | exact absurd rfl hstop
    let ⟨v,r⟩ ← readBool (go b (.branch (.tail _ hop) (.tail _ (.head _))))
    return ⟨boolLit v,.both hop more h r⟩

theorem hit {xs a v} (fb) (h : keyLookup xs a = some v) :
    Run .call (.ap (table xs fb) a) v := by
  unfold keyLookup at h
  split at h
  · exact .lookup h
  · contradiction

def project (xs : Fields) (fb : Fallback) (a : E) (go : Next (table xs fb) a) :
    Reply (table xs fb) a :=
  match h : keyLookup xs a with
  | some v => .ok ⟨v,hit _ h⟩
  | none =>
    match fb with
    | none => .error "missing key or non-string argument to object"
    | some (p,b) =>
      match m : bindArgs p a with
      | none => .error "argument does not match fallback"
      | some bs => do
        let ⟨v,r⟩ ← go (replace (dict bs) b) (.miss h m)
        return ⟨v,.fallback h m r⟩

def combine (a b : E) : Reply (.fn "Merge") (arr [a,b]) := do
  let some ⟨(xs,f),hx⟩ := asTable a | Count.error "Merge expects two objects"
  let some ⟨(ys,g),hy⟩ := asTable b | Count.error "Merge expects two objects"
  return ⟨deepMerge (depth (fields ys)) xs ys f g, by
    change a = table xs f at hx
    change b = table ys g at hy
    subst a b
    exact .merge⟩

def enumerateKeys (a : E) : Reply (.fn "Keys") a := do
  let some ⟨(xs,f),hx⟩ := asTable a | Count.error "Keys expects an object"
  return ⟨keyArray xs, by
    change a = table xs f at hx
    subst a
    exact .keys⟩

def joinText (a : E) : Reply (.fn "Join") a :=
  match h : joinStrings a with
  | none => .error "Join expects [separator, array of strings]"
  | some s => Count.add (List.replicate s.utf8ByteSize .nil) (.ok ⟨.lit "str" s,.join h⟩)



/-- Dispatch operations whose results are always data without callbacks. -/
def dataPrimitive (name : String) (arg : E) : Reply (.fn name) arg :=
  match name with
  | "Keys" => enumerateKeys arg
  | "Join" => joinText arg
  | name =>
    if h : tags name = .prim then
      match eq : scalarEval name arg with
      | .ok (k,v) => .ok ⟨.lit k v,.scalar h eq⟩
      | .error msg => .error msg
    else .error ("invalid argument to " ++ name)

def primitive (op : String) (a : E) (go : Next (.fn op) a) : Reply (.fn op) a :=
  match op,a with
  | "If", .cell none c (.cell none t (.cell none e .nil)) => choose c t e go
  | "And", .cell none x (.cell none y .nil) => logic "And" (by simp) x y go
  | "Or", .cell none x (.cell none y .nil) => logic "Or" (by simp) x y go
  | "Merge", .cell none x (.cell none y .nil) => combine x y
  | "Map", v =>
    if h : callable v then .ok ⟨_, .partialMap h⟩ else .error "Map expects a function or object"
  | "Fold", v =>
    if h : callable v then .ok ⟨_, .partialFold h⟩ else .error "Fold expects a function or object"
  | "Filter", v =>
    if h : callable v then .ok ⟨_, .partialFilter h⟩ else .error "Filter expects a function or object"
  | name,arg => dataPrimitive name arg

/-- A lambda consumes one tuple at a time. Tail recursion avoids building
    an application tree as deep as the input. -/
def foldLoop {p b seed xs}
    (go : Next (.ap (.fn "Fold") (.lam p b)) (arr [seed,arr xs]))
    (a : E) (rest : List E) (h : Bridge.Prefix (.lam p b) seed xs a rest) :
    Reply (.ap (.fn "Fold") (.lam p b)) (arr [seed,arr xs]) :=
  match rest with
  | [] => .ok ⟨a,.fold h.done⟩
  | x::ys => do
    let ⟨y,rx⟩ ← go x (.foldItem h)
    match m : bindArgs p (arr [a,y]) with
    | none => .error "pattern mismatch or impure argument to low binder"
    | some bs =>
      let ⟨v,rv⟩ ← go (replace (dict bs) b) (.foldBody h rx m)
      foldLoop go v ys (h.more rx m rv)

def runFold (g seed : E) (xs : List E)
    (go : Next (.ap (.fn "Fold") g) (arr [seed,arr xs])) :
    Reply (.ap (.fn "Fold") g) (arr [seed,arr xs]) :=
  match g with
  | .lam _ _ => do
    let ⟨a,h⟩ ← go seed .foldSeed
    foldLoop go a xs ⟨seed,rfl,h⟩
  | g => do
    let ⟨v,h⟩ ← go (foldExpr g seed xs) .fold
    return ⟨v,.fold h⟩

def dispatch (f a : E) (go : Next f a) : Reply f a :=
  match f with
  | .lam p b =>
    match m : bindArgs p a with
    | none => .error "pattern mismatch or impure argument to low binder"
    | some bs => do
      let ⟨v,r⟩ ← go (replace (dict bs) b) (.beta m)
      return ⟨v,.beta m r⟩
  | .fn op => primitive op a go
  | .ap (.fn "Map") g =>
    match asArray a with
    | none => .error "Map expects an array"
    | some ⟨xs,eq⟩ => by
      subst a
      exact do
        let ⟨ys,h⟩ ← mapItems (E.ap g) xs (fun x hx => go (.ap g x) (.item hx))
        return ⟨arr ys,.map h⟩
  | .ap (.fn "Fold") g =>
    match Native.foldArgs a with
    | none => .error "Fold expects [seed, array]"
    | some ⟨(seed,xs),eq⟩ => by
      subst a
      exact runFold g seed xs go
  | .ap (.fn "Filter") g =>
    match asArray a with
    | none => .error "Filter expects an array"
    | some ⟨xs,eq⟩ => by
      subst a
      exact do
        let ⟨bs,h⟩ ← mapItems (E.ap g) xs (fun x hx => go (.ap g x) (.test hx))
        let some ⟨ys,s⟩ := select xs bs | Count.error "Filter predicate must return a boolean"
        return ⟨arr ys,.filter h s⟩
  | objVal =>
    match asTable objVal with
    | none => .error "expected a function or object"
    | some ⟨t,eq⟩ => by
      subst objVal
      exact project t.1 t.2 a go

def applyFn (f a g : E) (h : Run .eval f g) (go : Child (.ap f a)) :
    Result (.ap f a) := do
  if let .fn op := g then
    if hop : op ∈ ["If","And","Or"] then
      if let some ⟨xs,eq⟩ := asArray a then
        return ← (by
          subst a
          exact do
            let ⟨v,r⟩ ← primitive op (arr xs) (fun c hc => go c (.lazy h hc))
            return ⟨v,.lazy hop h r⟩ : Result _)
  let ⟨u,hu⟩ ← go a .actual
  let ⟨v,r⟩ ← Count.add [.ap g u] (dispatch g u (fun c hc => go c (.eager h hu hc)))
  return ⟨v,.strict h hu r⟩

def node (e : E) (go : Child e) : Result e :=
  match e with
  | .v x | .g x => .error ("unbound variable " ++ x)
  | .ref _ t => do
    let ⟨v,h⟩ ← go t .global
    return ⟨v,.global h⟩
  | .lit .. => .ok ⟨_,.literal⟩
  | .fn _ => .ok ⟨_,.builtin⟩
  | .lam .. => .ok ⟨_,.lambda⟩
  | .nil => .ok ⟨_,.nil⟩
  | .cell k a b => do
    let ⟨x,r⟩ ← go a .car
    let ⟨y,s⟩ ← go b .cdr
    return ⟨.cell k x y,.cell r s⟩
  | .obj xs => do
    let ⟨ys,r⟩ ← go xs .object
    return ⟨.obj ys,.object r⟩
  | .ap f a => do
    let ⟨g,h⟩ ← go f .callee
    applyFn f a g h go

def step (e : E) (go : Child e) : Result e :=
  match e with
  | .cell none x xs =>
    match asArray (.cell none x xs) with
    | some ⟨items,h⟩ => by
      rw [h] at go ⊢
      exact plainArray items go
    | none => node _ go
  | _ => node _ go

def evaluate (frm : Frame) : Result frm.term :=
  Count.add [frm.term] (step frm.term (fun c h => evaluate ⟨c,frm.ok.inv h⟩))
termination_by frm
decreasing_by exact h


end Clock
namespace Clock
open Bridge NewfoundJSON NewfoundJSON.Language
open Native (Exec save accessible cache)
def execute (σ : Defs) (ds : Bindings) (t : E) {δ g}
    (gs : Globals g δ) (pr : Progress δ σ) (ok : accepts g ds t = true) :
    Count {v : E // Exec σ ds t v} :=
  match ds with
  | [] => do
    let ⟨v,h⟩ ← evaluate ⟨link σ t,accessible gs pr ok⟩
    return ⟨v,.done h⟩
  | (x,e)::rest => do
    have he : scanDepth g blank 0 e = true ∧ accepts (addName g x) rest t = true := by
      simp only [accepts,Bool.and_eq_true] at ok
      exact ⟨ok.1.2,ok.2⟩
    let ⟨v,h⟩ ← evaluate ⟨link σ e,accessible gs pr he.1⟩
    let ⟨r,hr⟩ ← execute (save σ x v) rest t (more_globals gs he.1 x) (cache pr h x) he.2
    return ⟨r,.more h hr⟩

def run (ds : Bindings) (t : E) : Count E :=
  if ok : accepts noNames ds t = true then
    match execute emptyDefs ds t initial_globals (fun _ _ => .refl) ok with
    | .done n v => .done n v.val
    | .fail n msg => .fail n msg
  else .error "level clash, duplicate name or undefined variable"


end Clock
