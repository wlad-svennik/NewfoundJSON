import Routing
namespace Wire
open Bridge Native

def asData : Option A → Option S
  | some (.data s) => some s
  | _ => none

theorem asData_ok {a s} : asData a = some s ↔ a = some (.data s) := by
  cases a with
  | none => simp [asData]
  | some x => cases x <;> simp [asData]

def asList : Option A → Option (B × S)
  | some (.data (.many n s)) => some (n,s)
  | _ => none

theorem asList_ok {a p} : asList a = some p ↔ a = some (.data (.many p.1 p.2)) := by
  rcases p with ⟨n,s⟩
  cases a with
  | none => simp [asList]
  | some x =>
    cases x <;> try simp [asList]
    case data t => cases t <;> simp [asList]

/-- A data cell is packed as one shape. Keep the lambda of a lookup
    table separate so a miss can be analysed at its actual argument. -/
def assemble (k : Option String) (a b : A) : Option A :=
  match k,a,b with
  | _,.data x,.data y => some (.data (.cell k x y))
  | none,.data (.obj _),.lam .. => some (.cell none a b)
  | _,_,_ => none

theorem assemble_ok {k a b c x y} (p : Rep a x) (q : Rep b y)
    (ok : assemble k a b = some c) : Rep c (.cell k x y) := by
  unfold assemble at ok
  split at ok <;> try contradiction
  · cases ok; apply Rep.data; rw [Fits]; exact ⟨_,_,rfl,p.info,q.info⟩
  · cases ok; exact .cell p q

/-- Fuel bounds the height of an abstract evaluation. Exhaustion declines
    certification. Data arrays are analysed once, regardless of maxItems.
    Intermediate branches keep tuple slots for later pattern matching.
    For the final result, bound the two complete alternatives separately. -/
def analyseAt : Nat → Bool → A → Option A
  | 0, _, _ => none
  | m+1, output, t =>
    let go := analyseAt m false
    match t with
    | .data s => some (.data s)
    | .prim op => some (.prim op)
    | .lam p b => some (.lam p b)
    | .ref a => go a
    | .obj f => (asData (go f)).bind fun s => some (.data (.obj s))
    | .cell k a b => (go a).bind fun x => (go b).bind (assemble k x)
    | .ap f a => (go f).bind fun fn => (go a).bind (invoke go fn)
    -- Output lengths can only shrink, independently of the predicate.
    | .filter _ a => (asList (go a)).bind fun p => some (.data (.many p.1 p.2))
    | .map f a => (go f).bind fun fn => (asList (go a)).bind fun p =>
        (asData (go (.ap fn (.data p.2)))).bind fun elt => some (.data (.many p.1 elt))
    | .branch _ a b => (asData (go a)).bind fun x =>
        (asData (go b)).bind fun y =>
          some (.data (if output then joinShape x y else Fold.joinState x y))
    | .logic _ a b => (asData (go a)).bind fun _ =>
        (asData (go b)).bind fun _ => some (.data (.atom false (.num 5)))
    | _ => none

theorem analyseAt_ok (m : Nat) (output : Bool) : Sound (analyseAt m output) := by
  induction m generalizing output with
  | zero => intro _ _ _ _ _ h; cases h
  | succ m ih =>
    have ih : Sound (analyseAt m false) := ih false
    intro a b e v rep ok r
    cases rep <;> simp only [analyseAt, Option.bind_eq_some,asData_ok,asList_ok,
      Option.some.injEq,reduceCtorEq] at ok
    case data h =>
      subst b; rw [data_id h.pure r]; exact .data h
    case prim => subst b; cases r; exact .prim
    case lam h =>
      subst b; cases r; exact .lam h
    case ref h => cases r with | global g => exact ih h ok g
    case obj h =>
      obtain ⟨s,hs,rfl⟩ := ok
      cases r with
      | object hr =>
        apply Rep.data; rw [Fits]; exact ⟨_,rfl,(ih h hs hr).info⟩
    case cell h k =>
      obtain ⟨_,hs,_,ht,e⟩ := ok
      cases r with
      | cell x y => exact assemble_ok (ih h hs x) (ih k ht y) e
    case ap h k =>
      apply app_ok ih h k _ r
      simpa only [Option.bind_eq_some] using ok
    case filter _ k =>
      obtain ⟨⟨n,s⟩,hs,rfl⟩ := ok
      obtain ⟨_,_,_,_,_,_,ra,_,sel,rfl⟩ := filtered_run r
      exact .data (fits_sublist (ih k hs ra).info sel.sublist)
    case map h k =>
      obtain ⟨_,hf,⟨n,s⟩,hs,_,ht,rfl⟩ := ok
      exact .data (map_ok ih h k hf hs ht r)
    case branch _ h k =>
      obtain ⟨s,hs,t,ht,rfl⟩ := ok
      have fit := if_result r (Fits s) (Fits t)
        (fun rx => (ih h hs rx).info) (fun ry => (ih k ht ry).info)
        (fun hx => hx.pure) (fun hy => hy.pure)
      cases output
      · exact .data (Fold.join_ok fit)
      · exact .data (either_ok fit)
    case logic h k =>
      obtain ⟨_,_,_,_,rfl⟩ := ok
      exact .data (logic_result r)

def analyse (m : Nat) := analyseAt m false
theorem analyse_ok (m : Nat) : Sound (analyse m) := analyseAt_ok m false

def program (m : Nat) (σ : Store) : Bindings → E → Option S
  | [], t => asData (analyseAt m true (code σ t))
  | (x,e)::ds, t =>
    (analyse m (code σ e)).bind fun a => program m (fun y => if x = y then a else σ y) ds t

theorem prog_ok {m σ δ ds t s v} (support : Supports σ δ)
    (ok : program m σ ds t = some s) (run : Exec δ ds t v) : Fits s v := by
  induction run generalizing σ with
  | done h => exact (analyseAt_ok m true (source_ok support _) (asData_ok.mp ok) h).info
  | more h _ ih =>
    rw [program,Option.bind_eq_some] at ok
    obtain ⟨a,ha,ok⟩ := ok
    apply ih _ ok
    intro y
    simp only [save]
    split
    · exact analyse_ok m (source_ok support _) ha h
    · exact support y

def inputStore (schema : S) : Store := fun x => if "INPUT" = x then .data schema else .hole

def infer (m : Nat) (schema : S) (ds : Bindings) (t : E) : Option B :=
  (program m (inputStore schema) ds t).bind fun s => some (width s)

/-- Static certification quantifies over future input values, with no
    hypothesis about how the schema, expression or limits were obtained. -/
theorem infer_sound {m schema ds t b input v}
    (ok : infer m schema ds t = some b)
    (valid : Fits schema input)
    (r : Native.run (("INPUT", input)::ds) t = .ok v) :
    pureJSON v = true ∧ (render v false).utf8ByteSize ≤ b.val := by
  rw [infer,Option.bind_eq_some] at ok
  obtain ⟨s,hs,eq⟩ := ok
  cases eq
  cases (run_sound r).2.1 with
  | more hi he =>
    rw [data_link valid.pure] at hi
    cases data_id valid.pure hi
    have h : Supports (inputStore schema) (save emptyDefs "INPUT" input) := by
      intro k
      unfold inputStore save
      split
      · exact .data valid
      · exact .hole
    have fitted := prog_ok h hs he
    exact ⟨fitted.pure,payload fitted⟩

#print axioms FP.rendered
#print axioms Arith.calc_ok
#print axioms project_ok
#print axioms fallback_ok
#print axioms Overlay.nested_safe
#print axioms Overlay.deep_ok
#print axioms TextBounds.keys_fit
#print axioms TextBounds.join_fit
#print axioms infer_sound
end Wire
