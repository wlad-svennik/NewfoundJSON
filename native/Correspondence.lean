/-
Successful evaluation at the Python AST boundary. The named rules do not
refer to the target reduction or to a proof of reachability. They keep the
source argument order and successful call branches. Scalar operations use the
executable specification in Scalar.lean. Erasure forgets their payloads.
-/
import Scalar

namespace Bridge
open NewfoundJSON NewfoundJSON.Language

def arr (xs : List E) := xs.foldr (E.cell none) E.nil

/-- Keep the first occurrence of each explicit key. The fallback is never called. -/
private def freshKeys (seen : Std.HashSet String) : List String → List String
  | [] => []
  | x::xs => if x ∈ seen then freshKeys seen xs else x :: freshKeys (seen.insert x) xs

private theorem fresh_spec (xs : List String) (seen : Std.HashSet String) :
    (freshKeys seen xs).Sublist xs ∧ (freshKeys seen xs).Nodup ∧
    ∀ k, k ∈ freshKeys seen xs ↔ k ∈ xs ∧ k ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [freshKeys]
  | cons x xs ih =>
    rw [freshKeys]
    split
    · rename_i hx
      obtain ⟨sub,nd,mem⟩ := ih seen
      refine ⟨.cons _ sub,nd,fun k => ?_⟩
      rw [mem,List.mem_cons]
      by_cases e : k = x
      · subst k; simp [hx]
      · simp [e]
    · rename_i hx
      obtain ⟨sub,nd,mem⟩ := ih (seen.insert x)
      refine ⟨.cons₂ _ sub,List.nodup_cons.mpr ⟨by simp [mem],nd⟩,fun k => ?_⟩
      by_cases e : k = x
      · subst k; simp [hx]
      · simp [mem,Std.HashSet.mem_insert,e,Ne.symm e]

/-- Compile the specification to a tail-recursive scan, including the
    case where all the names are distinct. -/
private def collectKeys (seen : Std.HashSet String) (rev : List String) : List String → List String
  | [] => rev.reverse
  | x::xs =>
    if x ∈ seen then collectKeys seen rev xs
    else collectKeys (seen.insert x) (x::rev) xs

private theorem collectKeys_eq (seen rev xs) :
    collectKeys seen rev xs = rev.reverse ++ freshKeys seen xs := by
  induction xs generalizing seen rev with
  | nil => simp [collectKeys,freshKeys]
  | cons x xs ih =>
    rw [collectKeys,freshKeys]
    split <;> simp [ih]

private def keysFast (s xs) := collectKeys s [] xs

@[csimp] private theorem keysFast_eq : freshKeys = keysFast := by
  funext s xs
  exact (collectKeys_eq s [] xs).symm

def keyNames (xs : Fields) := freshKeys ∅ (xs.map Prod.fst)
def keyArray (xs : Fields) := arr ((keyNames xs).map (E.lit "str"))

theorem keyNames_sublist (xs : Fields) : (keyNames xs).Sublist (xs.map Prod.fst) :=
  (fresh_spec _ _).1
theorem keyNames_nodup (xs : Fields) : (keyNames xs).Nodup := (fresh_spec _ _).2.1
theorem mem_keyNames {xs : Fields} {k} : k ∈ keyNames xs ↔ k ∈ xs.map Prod.fst := by
  simp [keyNames,(fresh_spec (xs.map Prod.fst) ∅).2.2]

theorem keyArray_pure (xs : Fields) : pureJSON (keyArray xs) = true := by
  unfold keyArray
  induction keyNames xs with
  | nil => rfl
  | cons _ _ ih => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih⟩

/-- No coercion or flattening. Only insert separators between strings.
    The accumulator makes the scan tail-recursive on the array spine. -/
def joinLoop (sep acc : String) : E → Option String
  | .nil => some acc
  | .cell none (.lit "str" x) xs => joinLoop sep (acc ++ sep ++ x) xs
  | _ => none

def joinStrings : E → Option String
  | .cell none (.lit "str" sep) (.cell none xs .nil) =>
    match xs with
    | .nil => some ""
    | .cell none (.lit "str" x) rest => joinLoop sep x rest
    | _ => none
  | _ => none

private theorem utf8_append (x y : String) :
    (x ++ y).utf8ByteSize = x.utf8ByteSize + y.utf8ByteSize := by
  obtain ⟨xs⟩ := x
  obtain ⟨ys⟩ := y
  change String.utf8ByteSize.go (xs++ys) = String.utf8ByteSize.go xs + String.utf8ByteSize.go ys
  induction xs with
  | nil => simp [String.utf8ByteSize.go]
  | cons x xs ih => simp only [List.cons_append,String.utf8ByteSize.go,ih]; omega

private theorem joinLoop_spec {sep acc xs s} (h : joinLoop sep acc xs = some s) :
    ∃ ss : List String, xs = arr (ss.map (E.lit "str")) ∧
      s.utf8ByteSize = acc.utf8ByteSize + (ss.map String.utf8ByteSize).sum +
        ss.length * sep.utf8ByteSize := by
  induction xs generalizing acc <;> unfold joinLoop at h <;> try contradiction
  case nil => cases h; exact ⟨[],rfl,by simp⟩
  case cell ih =>
    split at h <;> try contradiction
    rename_i x tail eq
    cases eq
    obtain ⟨ss,rfl,hs⟩ := ih h
    refine ⟨x::ss,rfl,?_⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, utf8_append] at *
    omega

theorem joinStrings_exact {a s} (h : joinStrings a = some s) :
    ∃ (sep : String) (ss : List String), a = arr [.lit "str" sep,arr (ss.map (E.lit "str"))] ∧
      s.utf8ByteSize = (ss.map String.utf8ByteSize).sum + (ss.length - 1) * sep.utf8ByteSize := by
  unfold joinStrings at h
  split at h <;> try contradiction
  rename_i sep xs
  split at h <;> try contradiction
  · cases h; exact ⟨sep,[],rfl,by simp; rfl⟩
  · rename_i x rest
    obtain ⟨ss,rfl,hs⟩ := joinLoop_spec h
    exact ⟨sep,x::ss,rfl,by simpa using hs⟩

theorem joinStrings_bound {a s} (h : joinStrings a = some s) :
    ∃ (sep : String) (ss : List String), a = arr [.lit "str" sep,arr (ss.map (E.lit "str"))] ∧
      s.utf8ByteSize ≤ (ss.map String.utf8ByteSize).sum + ss.length * sep.utf8ByteSize := by
  obtain ⟨sep,ss,e,r⟩ := joinStrings_exact h
  exact ⟨sep,ss,e,by rw [r]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _⟩

/-- Build the finite left-associated expression in a single spine traversal. -/
def foldExpr (f a : E) : List E → E
  | [] => a
  | x::xs => foldExpr f (.ap f (arr [a,x])) xs

def keyLookup (xs : Fields) : E → Option E
  | .lit "str" key => findLast key xs
  | _ => none

def boolLit (b : Bool) := E.lit "bool" (if b then "true" else "false")

def depth : E → Nat
  | .ref _ t | .obj t | .lam _ t => depth t + 1
  | .cell _ a b | .ap a b => max (depth a) (depth b) + 1
  | _ => 0

/-- eval denotes a call to eval_expr. call is dispatch after the function
and (normally) its argument have been evaluated. -/
inductive Phase where | eval | call
open Phase

def callable : E → Bool
  | .fn _ | .lam .. | .obj _ | .cell none (.obj _) (.lam ..) | .ap (.fn "Map") _ | .ap (.fn "Fold") _
  | .ap (.fn "Filter") _ => true
  | _ => false

/-- A Boolean result for each original element, in order. -/
inductive Select : List E → List E → List E → Prop where
  | nil : Select [] [] []
  | keep : Select xs bs ys → Select (x::xs) (boolLit true::bs) (x::ys)
  | skip : Select xs bs ys → Select (x::xs) (boolLit false::bs) ys

theorem Select.sublist {xs bs ys} (s : Select xs bs ys) : ys.Sublist xs := by
  induction s with
  | nil => exact .slnil
  | keep _ ih => exact .cons₂ _ ih
  | skip _ ih => exact .cons _ ih

/-- Tail recursive selection. Erasure removes the invariant and its masks. -/
def selectLoop (all flags : List E) (xs bs acc : List E)
    (inv : ∀ ys, Select xs bs ys → Select all flags (acc.reverse ++ ys)) :
    Option {ys : List E // Select all flags ys} :=
  match xs,bs with
  | [],[] => some ⟨acc.reverse, by simpa using inv [] .nil⟩
  | x::tail,.lit "bool" "true"::rest =>
    selectLoop all flags tail rest (x::acc) (by
      intro ys h
      simpa using inv (x::ys) (.keep h))
  | _::tail,.lit "bool" "false"::rest =>
    selectLoop all flags tail rest acc (fun ys h => inv ys (.skip h))
  | _,_ => none

def select (xs bs : List E) : Option {ys : List E // Select xs bs ys} :=
  selectLoop xs bs xs bs [] (fun _ h => h)

theorem Select.complete {xs bs ys} (s : Select xs bs ys) :
    select xs bs = some ⟨ys,s⟩ := by
  suffices ∀ all flags acc inv, selectLoop all flags xs bs acc inv =
      some ⟨acc.reverse ++ ys, inv ys s⟩ by
    simpa using this xs bs [] (fun _ h => h)
  induction s with
  | nil => intro all flags acc inv; simp [selectLoop]
  | keep _ ih =>
    intro all flags acc inv
    erw [selectLoop.eq_2, ih]
    simp
  | skip _ ih =>
    intro all flags acc inv
    erw [selectLoop.eq_3, ih]

inductive Run : Phase → E → E → Prop where
  | literal : Run eval (.lit k v) (.lit k v)
  | builtin : Run eval (.fn op) (.fn op)
  | global : Run eval t r → Run eval (.ref name t) r
  | lambda : Run eval (.lam p b) (.lam p b)
  | nil : Run eval .nil .nil
  | cell : Run eval x x' → Run eval xs xs' →
      Run eval (.cell k x xs) (.cell k x' xs')
  | object : Run eval xs ys → Run eval (.obj xs) (.obj ys)
  | strict : Run eval f f' → Run eval a a' → Run call (.ap f' a') r →
      Run eval (.ap f a) r
  | lazy : op ∈ ["If","And","Or"] → Run eval f (.fn op) →
      Run call (.ap (.fn op) (arr xs)) r → Run eval (.ap f (arr xs)) r
  | beta : bindArgs p a = some bs → Run eval (replace (dict bs) b) r →
      Run call (.ap (.lam p b) a) r
  | lookup : findLast key xs = some v →
      Run call (.ap (table xs fb) (.lit "str" key)) v
  | fallback : keyLookup xs a = none → bindArgs p a = some bs →
      Run eval (replace (dict bs) b) r →
      Run call (.ap (table xs (some (p,b))) a) r
  | branchT : Run eval c (boolLit true) → Run eval t r →
      Run call (.ap (.fn "If") (arr [c,t,e])) r
  | branchF : Run eval c (boolLit false) → Run eval e r →
      Run call (.ap (.fn "If") (arr [c,t,e])) r
  | keys : Run call (.ap (.fn "Keys") (table xs fb)) (keyArray xs)
  | join : joinStrings a = some s → Run call (.ap (.fn "Join") a) (.lit "str" s)
  | scalar : tags op = .prim → scalarEval op a = .ok (k,v) → Run call (.ap (.fn op) a) (.lit k v)
  | short : op ∈ ["And","Or"] → flag = (op == "Or") → Run eval a (boolLit flag) →
      Run call (.ap (.fn op) (arr [a,b])) (boolLit flag)
  | both : op ∈ ["And","Or"] → flag = (op == "And") → Run eval a (boolLit flag) → Run eval b (boolLit result) →
      Run call (.ap (.fn op) (arr [a,b])) (boolLit result)
  | partialFold : callable f = true → Run call (.ap (.fn "Fold") f) (.ap (.fn "Fold") f)
  | fold : Run eval (foldExpr f a xs) v →
      Run call (.ap (.ap (.fn "Fold") f) (arr [a,arr xs])) v
  | partialFilter : callable f = true → Run call (.ap (.fn "Filter") f) (.ap (.fn "Filter") f)
  | filter : Run eval (arr (xs.map (E.ap f))) (arr bs) → Select xs bs ys →
      Run call (.ap (.ap (.fn "Filter") f) (arr xs)) (arr ys)
  | partialMap : callable f = true → Run call (.ap (.fn "Map") f) (.ap (.fn "Map") f)
  | map : Run eval (arr (xs.map (E.ap f))) (arr ys) →
      Run call (.ap (.ap (.fn "Map") f) (arr xs)) (arr ys)
  | merge : Run call (.ap (.fn "Merge") (arr [table xs f,table ys g]))
      (deepMerge (depth (fields ys)) xs ys f g)

/-- Zero or more reductions in the published direct model. -/
inductive Steps : Tm → Tm → Prop where
  | refl : Steps t t
  | one : Reduce t u → Steps t u
  | trans : Steps t u → Steps u v → Steps t v

theorem Steps.lift {a b} (p : Steps a b) (F : Tm → Tm)
    (h : ∀ {x y}, Reduce x y → Reduce (F x) (F y)) : Steps (F a) (F b) := by
  induction p with
  | refl => exact .refl
  | one e => exact .one (h e)
  | trans _ _ i j => exact .trans i j

theorem Steps.binary {a a' b b'} {op : B} (p : Steps a a') (q : Steps b b') :
    Steps (.two op a b) (.two op a' b') :=
  .trans (p.lift (fun t => .two op t b) (fun r => .left r))
    (q.lift (.two op a') (fun r => .right r))

theorem array_eq (ρ xs) : erase ρ (arr xs) = array (xs.map (erase ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change pair _ (erase ρ (arr xs)) = pair _ (array (xs.map (erase ρ)))
    rw [ih]

theorem beta_step {p a bs} (m : bindArgs p a = some bs) (b ρ) :
    Reduce (app (erase ρ (.lam p b)) (erase ρ a)) (erase ρ (replace (dict bs) b)) := by
  obtain ⟨ns,hc,mat⟩ := binding m ρ
  rw [named_beta ns hc]
  exact .beta mat

theorem miss_step {p a bs} (m : bindArgs p a = some bs) (xs b ρ) :
    Reduce (app (erase ρ (table xs (some (p,b)))) (erase ρ a))
      (erase ρ (replace (dict bs) b)) := by
  obtain ⟨ns,hc,mat⟩ := binding m ρ
  rw [named_beta ns hc]
  simp only [table,erase,erase_fields]
  exact .miss mat

theorem hit_step {xs key v} (h : findLast key xs = some v) (fb ρ) :
    Reduce (app (erase ρ (table xs fb)) (.con .atom)) (erase ρ v) := by
  cases fb with
  | none =>
    simp only [table,erase,erase_fields]
    exact .lookup (find_payload h _)
  | some f =>
    cases f
    simp only [table,erase,erase_fields]
    exact .hit (find_payload h _)

theorem erase_fold (ρ f a xs) :
    erase ρ (foldExpr f a xs) = foldTerm (erase ρ f) (erase ρ a) (xs.map (erase ρ)) := by
  induction xs generalizing a <;> simp [foldExpr,foldTerm, *,erase,array_eq,app]

theorem fold_step (ρ f a xs) :
    Reduce (erase ρ (.ap (.ap (.fn "Fold") f) (arr [a,arr xs])))
      (erase ρ (foldExpr f a xs)) := by
  rw [erase_fold]
  simp only [erase,array_eq,List.map_cons,List.map_nil]
  exact .fold

theorem map_step (ρ f xs) :
    Reduce (erase ρ (.ap (.ap (.fn "Map") f) (arr xs)))
      (erase ρ (arr (xs.map (E.ap f)))) := by
  simp only [erase, array_eq, List.map_map]
  simpa only [List.map_map] using (Reduce.map (f := erase ρ f) (xs := xs.map (erase ρ)))

theorem tests_step (ρ f xs) :
    Reduce (erase ρ (.ap (.ap (.fn "Filter") f) (arr xs)))
      (erase ρ (arr (xs.map (E.ap f)))) := by
  simp only [erase, array_eq, List.map_map]
  simpa only [List.map_map] using (Reduce.tests (f := erase ρ f) (xs := xs.map (erase ρ)))

theorem bool_step {op} (h : op ∈ ["And","Or"]) (a b flag ρ) :
    Reduce (erase ρ (.ap (.fn op) (arr [a,b]))) (erase ρ (boolLit flag)) := by
  simp at h
  rcases h with rfl|rfl <;> exact .scalar

/-- Every successful evaluation in the named semantics projects to a
finite path, for any assignment of the remaining local variables. -/
theorem forward {phase e v} (run : Run phase e v) (ρ : Env) :
    Steps (erase ρ e) (erase ρ v) := by
  induction run with
  | literal | builtin | lambda | nil | partialMap _ | partialFilter _ | partialFold _ => exact .refl
  | global _ ih => exact ih
  | cell _ _ ix iy => exact .binary ix iy
  | object _ ih => exact ih.lift obj (fun e => .arg e)
  | strict _ _ _ i j k => exact .trans (.binary i j) k
  | lazy _ _ _ i j => exact .trans (.binary i .refl) j
  | beta m _ ih => exact .trans (.one (beta_step m _ _)) ih
  | lookup h => exact .one (hit_step h _ _)
  | fallback _ m _ ih => exact .trans (.one (miss_step m _ _ _)) ih
  | branchT _ _ _ ih => exact .trans (.one .yes) ih
  | branchF _ _ _ ih => exact .trans (.one .no) ih
  | keys => exact .one (.keys (pure_data (keyArray_pure _) _))
  | join _ => exact .one .scalar
  | scalar h _ =>
    simp only [erase,h]
    exact .one .scalar
  | short h _ _ _ => exact .one (bool_step h _ _ _ _)
  | both h _ _ _ _ _ => exact .one (bool_step h _ _ _ _)
  | fold _ ih => exact .trans (.one (fold_step _ _ _ _)) ih
  | filter _ s _ =>
    simp only [erase,array_eq]
    exact .one (.filter (s.sublist.map _))
  | map _ ih => exact .trans (.one (map_step _ _ _)) ih
  | merge => exact .one (.merge (deep_merge_sound _ _ _ _ _ _))

/- Acyclic top-level definitions. As in _run, the interpreter caches
evaluated right-hand sides. The model inlines source expressions. -/
def emptyDefs : Defs := fun x => .g x

def setDef (δ : Defs) (x : String) (e : E) : Defs :=
  fun y => if x = y then link δ e else δ y

def expand (δ : Defs) : Bindings → E → E
  | [], t => link δ t
  | (x,e)::ds, t => expand (setDef δ x e) ds t

inductive Program : Defs → Bindings → E → E → Prop where
  | done : Run eval (link δ e) (link δ v) → Program δ [] e (link δ v)
  | more : Run eval (link δ e) (link δ v) →
      Program (setDef δ x v) ds t r → Program δ ((x,e)::ds) t r

def Progress (δ σ : Defs) := ∀ x ρ, Steps (erase ρ (δ x)) (erase ρ (σ x))

theorem link_steps {δ σ} (h : Progress δ σ) (e ρ) :
    Steps (erase ρ (link δ e)) (erase ρ (link σ e)) := by
  induction e generalizing ρ with
  | v | lit | fn | nil => exact .refl
  | g x => exact h x ρ
  | ref _ _ ih => exact ih ρ
  | obj _ ih => exact (ih ρ).lift obj (fun e => .arg e)
  | lam p _ ih =>
    exact (ih (under (names p) ρ)).lift (.lam (shape p)) (fun e => .body e)
  | cell _ _ _ ix iy => exact .binary (ix ρ) (iy ρ)
  | ap _ _ ix iy => exact .binary (ix ρ) (iy ρ)

theorem extend_progress {δ σ} (h : Progress δ σ) {e v}
    (run : Run eval (link σ e) (link σ v)) (x) :
    Progress (setDef δ x e) (setDef σ x v) := by
  intro y ρ
  simp only [setDef]
  split
  · exact .trans (link_steps h _ _) (forward run _)
  · exact h y ρ

theorem program_forward {σ ds t r} (p : Program σ ds t r)
    {δ} (ok : Progress δ σ) (ρ) :
    Steps (erase ρ (expand δ ds t)) (erase ρ r) := by
  induction p generalizing δ with
  | done h => exact .trans (link_steps ok _ _) (forward h _)
  | more run _ ih => exact ih (extend_progress ok run _)

theorem correspondence {ds t r} (p : Program emptyDefs ds t r) :
    Steps (erase nilEnv (expand emptyDefs ds t)) (erase nilEnv r) :=
  program_forward p (δ := emptyDefs) (fun _ _ => .refl) _

theorem Steps.preserve {t u} (h : Steps t u) (sn : Terminates t) : Terminates u := by
  induction h with
  | refl => exact sn
  | one r => exact sn.inv r
  | trans _ _ i j => exact j (i sn)

theorem result_normalises {ds t r} (p : Program emptyDefs ds t r)
    (c : checked (erase nilEnv (expand emptyDefs ds t)) = true) :
    Terminates (erase nilEnv r) :=
  (correspondence p).preserve (checked_normalisation c)

#print axioms named_beta
#print axioms deep_merge_sound
#print axioms forward
#print axioms correspondence
#print axioms result_normalises

end Bridge
