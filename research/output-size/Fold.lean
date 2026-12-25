import NativeWork

/- A bounded left fold in the checked front end. The callback is ordinary
   native syntax. The loop is structural recursion on external JSON data. -/
namespace Wire.Fold
open Bridge Native Cost

/-- Forget the internal structure of composite accumulators between steps.
    Otherwise even the symbolic tree for [a,a] can grow exponentially. -/
def summary (s : S) : S :=
  let b := B.num (width s).val
  match s with
  | .atom i _ => .atom i b
  | _ => .cap b

theorem summary_ok {s v} (h : Fits s v) : Fits (summary s) v := by
  have a := bounds h false false
  have b := h.pure
  cases s <;> simp only [summary, Fits, B.val]
  case atom => rw [Fits] at h; exact h
  all_goals exact ⟨b,a⟩

def initial (v : E) : S :=
  match v with
  | .lit .. => .atom (Num.isInt v) (.num (measure v))
  | _ => .cap (.num (measure v))

theorem initial_ok {v} (h : pureJSON v = true) : Fits (initial v) v := by
  cases v <;> simp only [initial,Fits,B.val]
  case lit => exact ⟨⟨_,_,rfl⟩,id, Nat.le_refl _⟩
  all_goals exact ⟨h,Nat.le_refl _⟩

structure Budget where
  bytes : Nat
  work : Nat

/-- The array can stop at *any* prefix. Include the current size even if
    the next step shrinks it. Count one unit per cons and one for nil.
    Fold uses concrete schema limits, so no formula from an earlier step
    survives into the next. Refuse extremely large intermediate bounds. -/
def analyse (m : Nat) (f : A) (item : S) : Nat → S → Option Budget
  | 0, a => some ⟨(width a).val, 1⟩
  | n+1, a => do
    let z ← estimate m (.ap (.ap f (.data a)) (.data item))
    let s ← asData (some z.1)
    guard ((width s).val < 2^256 && z.2.val < 2^256)
    let rest ← analyse m f item n (summary s)
    return ⟨max (width a).val rest.bytes, 1 + (z.2.val + rest.work)⟩

/-- No inferred bound or item cap is passed to the meter. -/
def loop (m : Nat) (f : E) (a : E) : List E → R
  | [] => pay 1 (give a)
  | x::xs => pay 1 (next (eval m (.ap (.ap f a) x)) fun b => loop m f b xs)

def Output (bytes : Nat) (v : E) :=
  pureJSON v = true ∧ (render v false).utf8ByteSize ≤ bytes

theorem sound {m f g item n a b acc xs} (fn : Rep f g)
    (ok : analyse m f item n a = some b) (ha : Fits a acc)
    (len : xs.length ≤ n) (els : ∀ x ∈ xs, Fits item x) :
    Within (Output b.bytes) b.work (loop m g acc xs) := by
  induction n generalizing a b acc xs with
  | zero =>
    cases xs with
    | cons => simp at len
    | nil =>
      cases ok
      exact charge (Nat.le_refl 1) (ret (n:=0) ⟨ha.pure,payload ha⟩)
  | succ n ih =>
    simp only [analyse,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨z,hz,s,hs,_,_,rest,hr,rfl⟩ := ok
    have eq := Option.some.inj (asData_ok.mp hs)
    dsimp only
    cases xs with
    | nil =>
      exact charge (Nat.le_refl 1) (ret ⟨ha.pure,
        Nat.le_trans (payload ha) (Nat.le_max_left ..)⟩)
    | cons x xs =>
      have rep := Rep.ap (.ap fn (.data ha)) (.data (els x (.head _)))
      have step := estimate_sound m m (Nat.le_refl _) rep hz
      rw [eq] at step
      rw [loop]
      refine charge (Nat.le_refl 1) (bind_ok step ?_)
      intro y hy
      have tail := ih hr (summary_ok hy.info) (Nat.le_of_succ_le_succ len)
        (fun _ h => els _ (.tail _ h))
      exact tail.mono (Nat.le_refl _) fun _ hv =>
        ⟨hv.1, Nat.le_trans hv.2 (Nat.le_max_right ..)⟩

/-- Successful receipts describe ordinary native calls, in left-to-right order. -/
inductive Left (f : E) : E → List E → E → Prop where
  | nil : Left f a [] a
  | cons : Run .eval (.ap (.ap f a) x) b → Left f b xs v → Left f a (x::xs) v

theorem correct {m g a xs v} (h : Hit (loop m g a xs) v) : Left g a xs v := by
  induction xs generalizing a with
  | nil =>
    change some (Except.ok a : Except String E) = some (.ok v) at h
    cases h; exact .nil
  | cons x xs ih =>
    rw [loop] at h
    obtain ⟨_,step,tail⟩ := next_hit (r:=eval m (.ap (.ap g a) x))
      (f:=fun b => loop m g b xs) h
    exact .cons (eval_runs m step) (ih tail)

structure Plan where
  fuel : Nat
  step : E
  seed : E
  item : S
  count : Nat
  budget : Budget
  data : pureJSON seed = true
  checked : analyse fuel (code (fun _ => .hole) step) item count (initial seed) = some budget

def Plan.execute (p : Plan) (input : E) : R :=
  match asArray input with
  | none => fail "Fold requires an input array"
  | some xs =>
    if xs.val.length ≤ p.count && xs.val.all (validate p.item) then
      loop p.fuel (link emptyDefs p.step) p.seed xs.val
    else fail "input violates the declared shape or byte limits"

theorem Plan.sound (p : Plan) (input : E) :
    Within (Output p.budget.bytes) p.budget.work (p.execute input) := by
  unfold execute
  split
  · exact err
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    exact Fold.sound (source_ok (fun _ => Rep.hole) _) p.checked (initial_ok p.data)
      h.1 fun x hx => validate_ok (h.2 x hx)
  · exact err

theorem Plan.success {p : Plan} {input v} (h : Hit (p.execute input) v) :
    Output p.budget.bytes v ∧
    ∃ xs, input = arr xs ∧ Left (link emptyDefs p.step) p.seed xs v := by
  have out := (p.sound input).2
  unfold Hit at h
  rw [h] at out
  refine ⟨out,?_⟩
  unfold execute at h
  split at h <;> try cases h
  rename_i xs _
  split at h <;> try cases h
  exact ⟨xs.val,xs.property,correct h⟩

/-- At admission both quotas cover all inputs, including errors. -/
theorem Plan.admitted {p : Plan} {bytes units : Nat}
    (hb : p.budget.bytes ≤ bytes) (hu : p.budget.work ≤ units) (input : E) :
    Within (Output bytes) units (p.execute input) :=
  (p.sound input).mono hu fun _ h => ⟨h.1, Nat.le_trans h.2 hb⟩

#print axioms Plan.admitted
#print axioms Plan.sound
#print axioms Plan.success
end Wire.Fold
