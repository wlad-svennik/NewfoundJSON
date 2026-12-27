import Analyse
namespace Wire
open Bridge Native

/-- An independent structural validation pass on actual input data.
    No estimated output or observed output is consulted by this check. -/
def validate (s : S) (v : E) : Bool :=
  match s with
  | .cap b => pureJSON v && decide (measure v ≤ b.val)
  | .atom i b => match v with
    | .lit .. => (!i || Num.isInt v) && decide (measure v ≤ b.val)
    | _ => false
  | .key k => match v with
    | .lit "str" x => x == k
    | _ => false
  | .nil => match v with
    | .nil => true
    | _ => false
  | .obj fs => match v with
    | .obj x => validate fs x
    | _ => false
  | .cell k a b => match v with
    | .cell q x y => k == q && validate a x && validate b y
    | _ => false
  | .many n x => match asArray v with
    | none => false
    | some xs => decide (xs.val.length ≤ n.val) && xs.val.all (validate x)

theorem validate_ok {s v} (h : validate s v = true) : Fits s v := by
  induction s generalizing v <;> rw [Fits] <;> rw [@validate.eq_def] at h
  case cap => simpa using h
  case atom i b =>
    cases v <;> try contradiction
    cases i <;> simp_all
  case key =>
    simp only at h
    split at h <;> try contradiction
    simp at h; rw [h]
  case nil => cases v <;> first | rfl | contradiction
  case obj ih =>
    cases v <;> try contradiction
    exact ⟨_,rfl,ih h⟩
  case cell ix it =>
    cases v <;> try contradiction
    simp at h
    exact ⟨_,_,by rw [h.1.1],ix h.1.2,it h.2⟩
  case many ih =>
    simp only at h
    split at h <;> try contradiction
    rename_i xs _
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact ⟨xs.val,xs.property,h.1,fun _ hm => ih (h.2 _ hm)⟩

/-- A reusable execution plan. The certificate is a proposition, erased
    at runtime. Every run uses the exact same tree and schema. -/
structure Plan where
  schema : S
  defs : Bindings
  term : E
  bound : B
  checked : ∃ m, infer m schema defs term = some bound

def prepareParsed (schema : S) (ds : Bindings) (t : E) (fuel : Nat) : Except String Plan := do
  let dummy := ("INPUT",E.nil)::ds
  if !accepts noNames dummy t then throw "level clash, duplicate name or undefined variable"
  Purity.check dummy t
  if Flatten.enabled ds t then throw "uncertified: the schema planner does not support global Flatten"
  match h : infer fuel schema ds t with
  | none => throw "uncertified: unsupported result, unknown field or analysis depth exhausted"
  | some b => return ⟨schema,ds,t,b,fuel,h⟩

def prepare (schema : S) (src : String) (fuel : Nat := 256) : Except String Plan := do
  let (ds,t) ← Text.parse src
  prepareParsed schema ds t fuel

def Plan.run (p : Plan) (input : E) : Except String String :=
  if validate p.schema input then
    let ds := ("INPUT",input)::p.defs
    match Purity.check ds p.term with
    | .error msg => .error msg
    | .ok () =>
      match Native.run ds p.term with
      | .error msg => .error msg
      | .ok v => .ok (render v false)
  else .error "input violates the declared shape or byte limits"

/-- A bound for the actual bytes returned by the guarded API. No hypothesis
    of valid input is needed. Rejection and language errors have no payload. -/
theorem Plan.sound {p : Plan} {input output} (r : p.run input = .ok output) :
    output.utf8ByteSize ≤ p.bound.val := by
  unfold Plan.run at r
  split at r <;> try contradiction
  rename_i valid
  dsimp only at r
  split at r <;> try contradiction
  split at r <;> try contradiction
  rename_i v hv
  cases r
  obtain ⟨_,checked⟩ := p.checked
  exact (infer_sound checked (validate_ok valid) hv).2

def Plan.admit (p : Plan) (limit : Nat) : Bool := decide (p.bound.val ≤ limit)

theorem Plan.admitted {p : Plan} {input output limit} (ok : p.admit limit = true)
    (r : p.run input = .ok output) : output.utf8ByteSize ≤ limit :=
  Nat.le_trans (Plan.sound r) (of_decide_eq_true ok)

#print axioms validate_ok
#print axioms Plan.sound
#print axioms Plan.admitted
end Wire
