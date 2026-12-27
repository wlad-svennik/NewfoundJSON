/- The native evaluator. A successful call returns a value indexed by a
   derivation. Lean erases the derivations and the termination argument. -/
import Link
namespace Native
open Bridge NewfoundJSON NewfoundJSON.Language
abbrev Result (e : E) := Except String {v : E // Run .eval e v}
abbrev Reply (f a : E) := Except String {v : E // Run .call (.ap f a) v}
abbrev Next (f a : E) := ∀ c, Dispatch f a c → Result c
abbrev Child (e : E) := ∀ c, Calls e c → Result c

/-- Recognise a flat array in constant stack space. Only the reversed
    prefix is needed at runtime. -/
def arrayLoop (source : E) (e : E) (acc : List E)
    (inv : ∀ xs, e = arr xs → source = arr (acc.reverse ++ xs)) :
    Option {xs : List E // source = arr xs} :=
  match e with
  | .nil => some ⟨acc.reverse, by simpa using inv [] rfl⟩
  | .cell none a b => arrayLoop source b (a::acc) (by
      intro xs h
      simpa using inv (a::xs) (congrArg (E.cell none a) h))
  | _ => none

def asArray (e : E) : Option {xs : List E // e = arr xs} :=
  arrayLoop e e [] (fun _ h => h)

def foldArgs (e : E) : Option {p : E × List E // e = arr [p.1,arr p.2]} :=
  match e with
  | .cell none a (.cell none ys .nil) => do
    let ⟨xs,h⟩ ← asArray ys
    return ⟨(a,xs),by simp [arr,h]⟩
  | _ => none

def asFields (e : E) : Option {xs : Fields // e = fields xs} :=
  match e with
  | .nil => some ⟨[], rfl⟩
  | .cell (some k) a b => do
    let ⟨xs,h⟩ ← asFields b
    return ⟨(k,a)::xs, congrArg (E.cell (some k) a) h⟩
  | _ => none

/-- Read a long object in constant stack space, in the same order as asFields. -/
def fieldsLoop (source e : E) (acc : Fields)
    (inv : ∀ xs, e = fields xs → source = fields (acc.reverse ++ xs)) :
    Option {xs : Fields // source = fields xs} :=
  match e with
  | .nil => some ⟨acc.reverse, by simpa using inv [] rfl⟩
  | .cell (some k) a b => fieldsLoop source b ((k,a)::acc) (by
      intro xs h
      simpa using inv ((k,a)::xs) (congrArg (E.cell (some k) a) h))
  | _ => none

private theorem fieldsLoop_eq (source e acc inv) :
    fieldsLoop source e acc inv =
      (asFields e).map (fun p => ⟨acc.reverse ++ p.val, inv _ p.property⟩) := by
  induction e generalizing acc <;> try rfl
  case nil => simp [fieldsLoop,asFields]
  case cell k a b _ ih =>
    cases k with
    | none => rfl
    | some k =>
      rw [fieldsLoop,ih,asFields]
      cases h : asFields b with
      | none => rfl
      | some p => rcases p with ⟨xs,hx⟩; simp [List.reverse_cons]

def asFieldsFast (e : E) := fieldsLoop e e [] (fun _ h => h)

@[csimp] theorem asFields_eq_fast : asFields = asFieldsFast := by
  funext e
  unfold asFieldsFast
  rw [fieldsLoop_eq]
  cases asFields e <;> rfl

def asTable (e : E) : Option {t : Fields × Fallback // e = table t.1 t.2} :=
  match e with
  | .obj a => do
    let ⟨xs,h⟩ ← asFields a
    return ⟨(xs,none), congrArg E.obj h⟩
  | .cell none (.obj a) (.lam p b) => do
    let ⟨xs,h⟩ ← asFields a
    return ⟨(xs,some (p,b)), congrArg (fun t => E.cell none (.obj t) (.lam p b)) h⟩
  | _ => none

/-- Both ordinary array evaluation and Map use the same tail-recursive
    loop. The callback is fixed. The changing membership and prefix proofs
    disappear during compilation. -/
def walk (f : E → E) {all : List E} (go : ∀ x, x ∈ all → Result (f x))
    (xs acc : List E) (sub : xs ⊆ all)
    (inv : ∀ vs, Run .eval (arr (xs.map f)) (arr vs) →
      Run .eval (arr (all.map f)) (arr (acc.reverse ++ vs))) :
    Except String {ys : List E // Run .eval (arr (all.map f)) (arr ys)} :=
  match xs with
  | [] => .ok ⟨acc.reverse, by simpa using inv [] .nil⟩
  | x::tail => do
    let ⟨v,h⟩ ← go x (sub (.head _))
    walk f go tail (v::acc) (fun _ hy => sub (.tail _ hy)) (by
      intro vs r
      simpa using inv (v::vs) (.cell h r))

def mapItems (f : E → E) (xs : List E) (go : ∀ x, x ∈ xs → Result (f x)) :
    Except String {ys : List E // Run .eval (arr (xs.map f)) (arr ys)} :=
  walk f go xs [] (fun _ h => h) (fun _ h => h)

def plainArray (xs : List E) (go : Child (arr xs)) : Result (arr xs) := do
  let ⟨ys,h⟩ ← mapItems id xs (fun x hx => go x (.arrayItem hx))
  return ⟨arr ys, by simpa using h⟩

def readBool {e} (v : Result e) : Except String {b : Bool // Run .eval e (boolLit b)} := do
  match ← v with
  | ⟨.lit "bool" "true",h⟩ => return ⟨true,h⟩
  | ⟨.lit "bool" "false",h⟩ => return ⟨false,h⟩
  | _ => throw "expected a boolean"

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
  let some ⟨(xs,f),hx⟩ := asTable a | throw "Merge expects two objects"
  let some ⟨(ys,g),hy⟩ := asTable b | throw "Merge expects two objects"
  return ⟨deepMerge (depth (fields ys)) xs ys f g, by
    change a = table xs f at hx
    change b = table ys g at hy
    subst a b
    exact .merge⟩

def enumerateKeys (a : E) : Reply (.fn "Keys") a := do
  let some ⟨(xs,f),hx⟩ := asTable a | throw "Keys expects an object"
  return ⟨keyArray xs, by
    change a = table xs f at hx
    subst a
    exact .keys⟩

def joinText (a : E) : Reply (.fn "Join") a :=
  match h : joinStrings a with
  | none => .error "Join expects [separator, array of strings]"
  | some s => .ok ⟨.lit "str" s,.join h⟩

deriving instance DecidableEq for K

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
        let some ⟨ys,s⟩ := select xs bs | throw "Filter predicate must return a boolean"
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
  let ⟨v,r⟩ ← dispatch g u (fun c hc => go c (.eager h hu hc))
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

structure Frame where
  term : E
  ok : CallsEnd term

def smaller (y x : Frame) := Calls x.term y.term

theorem frameWF : WellFounded smaller := by
  have aux : ∀ t, (h : CallsEnd t) → Acc smaller ⟨t,h⟩ := by
    intro t h
    induction h with
    | intro t _ ih =>
      constructor
      rintro ⟨s,_⟩ e
      exact ih s e
  exact ⟨fun x => aux _ x.ok⟩

instance : WellFoundedRelation Frame := ⟨smaller,frameWF⟩

def evaluate (frm : Frame) : Result frm.term :=
  step frm.term (fun c h => evaluate ⟨c,frm.ok.inv h⟩)
termination_by frm
decreasing_by exact h

/-- The cache stores already linked values. The source model expands the
    original right-hand sides. Only the cache is needed at runtime. -/
def save (σ : Defs) (x : String) (v : E) : Defs :=
  fun y => if x = y then v else σ y

private def finishPrefix {source e : E} (ps : Prefix)
    (inv : ∀ v, Run .eval e v → Run .eval source (rebuild ps v))
    (r : Result e) : Result source := do
  let ⟨v,h⟩ ← r
  return ⟨rebuild ps v,inv _ h⟩

/-- Keep evaluated fields in reverse order. Each field value starts a fresh
    prefix, while the tail reuses this loop. The invariant is erased. -/
private def evalLoop (e : E) (ok : CallsEnd e) (source : E) (ps : Prefix)
    (inv : ∀ v, Run .eval e v → Run .eval source (rebuild ps v)) : Result source :=
  match e with
  | .cell (some k) a b => do
    let ⟨x,r⟩ ← evalLoop a (ok.inv .car) a [] (fun _ h => h)
    evalLoop b (ok.inv .cdr) source ((some k,x)::ps) (fun _ s => inv _ (.cell r s))
  | t => finishPrefix ps inv (step t (fun c h => evalLoop c (ok.inv h) c [] (fun _ r => r)))
termination_by (⟨e,ok⟩ : Frame)
decreasing_by
  · exact Calls.car
  · exact Calls.cdr
  · exact h

private theorem evalLoop_eq (e : E) (ok : CallsEnd e) (source : E) (ps : Prefix)
    (inv : ∀ v, Run .eval e v → Run .eval source (rebuild ps v)) :
    evalLoop e ok source ps inv = finishPrefix ps inv (evaluate ⟨e,ok⟩) := by
  induction ok generalizing source ps with
  | intro e children ih =>
    have ih0 (c : E) (h : Calls e c) : evalLoop c (children c h) c [] (fun _ r => r) =
        evaluate ⟨c,children c h⟩ := by
      rw [ih c h]
      cases evaluate ⟨c,children c h⟩ <;> rfl
    rw [evaluate,evalLoop.eq_def]
    split
    · rename_i k a b _
      rw [ih0 a .car]
      simp only [step,node]
      cases evaluate ⟨a,children a .car⟩ with
      | error => rfl
      | ok x =>
        obtain ⟨x,h⟩ := x
        simp only [bind,Except.bind]
        rw [ih b .cdr]
        cases evaluate ⟨b,children b .cdr⟩ <;> rfl
    · congr 2
      funext c h
      exact ih0 c h

private def evaluateFast (frm : Frame) : Result frm.term :=
  evalLoop frm.term frm.ok frm.term [] (fun _ h => h)

@[csimp] theorem evaluate_eq_fast : evaluate = evaluateFast := by
  funext frm
  rw [evaluateFast,evalLoop_eq]
  cases evaluate frm <;> rfl

#print axioms evaluate_eq_fast

inductive Exec : Defs → Bindings → E → E → Prop where
  | done : Run .eval (link σ t) v → Exec σ [] t v
  | more : Run .eval (link σ e) v → Exec (save σ x v) ds t r →
      Exec σ ((x,e)::ds) t r

theorem cache {δ σ e v} (pr : Progress δ σ) (h : Run .eval (link σ e) v) (x) :
    Progress (setDef δ x e) (save σ x v) := by
  intro y ρ
  simp only [setDef,save]
  split
  · exact .trans (link_steps pr _ _) (forward h _)
  · exact pr _ _

theorem sourceSteps {σ ds t v} (h : Exec σ ds t v) {δ} (pr : Progress δ σ) :
    Steps (erase nilEnv (expand δ ds t)) (erase nilEnv v) := by
  induction h generalizing δ with
  | done r => exact .trans (link_steps pr _ _) (forward r _)
  | more r _ ih => exact ih (cache pr r _)

theorem accessible {σ δ g e} (gs : Globals g δ) (pr : Progress δ σ)
    (ok : scanDepth g blank 0 e = true) : CallsEnd (link σ e) := by
  have c : checked (erase nilEnv (link δ e)) = true := typical_ambiguity gs ok _ _ _
  exact eval_accessible (safe ((link_steps pr e nilEnv).preserve
      (checked_normalisation c))) _ rfl

def execute (σ : Defs) (ds : Bindings) (t : E) {δ g}
    (gs : Globals g δ) (pr : Progress δ σ) (ok : accepts g ds t = true) :
    Except String {v : E // Exec σ ds t v} :=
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

def run (ds : Bindings) (t : E) : Except String E :=
  if ok : accepts noNames ds t = true then
    match execute emptyDefs ds t initial_globals (fun _ _ => .refl) ok with
    | .ok v => .ok v.val
    | .error msg => .error msg
  else .error "level clash, duplicate name or undefined variable"

/-- Soundness of the *executable* function, including the level check,
    named evaluation with cached globals, and reduction in the original model. -/
theorem run_sound {ds t v} (h : run ds t = .ok v) :
    accepts noNames ds t = true ∧ Exec emptyDefs ds t v ∧
    Steps (erase nilEnv (expand emptyDefs ds t)) (erase nilEnv v) ∧
    Terminates (erase nilEnv v) := by
  unfold run at h
  split at h
  · rename_i ok
    split at h
    · rename_i val _
      injection h with eq
      subst v
      have p := sourceSteps val.property (δ := emptyDefs) (fun _ _ => .refl)
      exact ⟨ok,val.property,p,p.preserve (checked_normalisation
        (program_checked initial_globals ok))⟩
    · contradiction
  · contradiction

#print axioms evaluate
#print axioms run_sound
end Native
