import IndexedGenerate
namespace Carry.FastCheck
open Depth Depth.Fast Std

/-- Building from the right preserves the first matching entry of
    List.lookup, even on repeated keys in an untrusted request. -/
def index {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] (xs : List (α × β)) : HashMap α β :=
  xs.foldr (fun p m => m.insert p.1 p.2) ∅

@[simp] theorem lookup {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] (xs : List (α × β)) (k : α) :
    (index xs)[k]? = xs.lookup k := by
  induction xs with
  | nil => simp [index]
  | cons a xs ih =>
    rcases a with ⟨a,b⟩
    unfold index at *
    by_cases h : a = k
    · subst k;simp [List.lookup]
    · have hn : (k == a) = false := by simpa using Ne.symm h
      simp [HashMap.getElem?_insert,List.lookup,h,hn,ih]

def table (a : Evidence) : C :=
  let rs := index a.res
  let ks := index a.kids
  let ans := index a.answers
  let free := index a.free
  { n := a.n, d := a.d, keys := a.keys
    res := fun i h => rs[(i,h)]?.getD []
    kid := fun t i => if t.k = .lam then rs[(i,t.h)]?.getD [] else ks[(t,i)]?.getD []
    ret := fun f x => ans[(f,x)]?.getD []
    calls := a.answers.map Prod.fst
    copies := a.copies, merges := a.merges
    captures := fun i => free[i]?.getD [] }

theorem table_eq (a : Evidence) : table a = a.table := by
  simp only [table,Evidence.table,lookup]

abbrev Fields := T → List Nat

/-- Missing children give empty premises. Keep all potentially populated
    keys, but always intersect them with the submitted key domain. -/
def childKeys (xs : List ((T × Nat) × Port)) : HashMap T (List Nat) :=
  xs.foldr (fun k m => m.insert k.1.1 (k.1.2 :: m.getD k.1.1 [])) ∅

theorem childKeys_hit (xs : List ((T × Nat) × Port)) (t i v)
    (h : ((t,i),v) ∈ xs) : i ∈ (childKeys xs).getD t [] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    unfold childKeys at *
    rw [List.foldr_cons,HashMap.getD_insert]
    rcases List.mem_cons.mp h with e|e
    · subst a;simp
    · specialize ih e
      split
      · rename_i he;rw [beq_iff_eq] at he;rw [he];exact .tail _ ih
      · exact ih

/-- Pass the finished tables as arguments so all calls share them. -/
@[noinline] def select (keys : List Nat) (ks : HashSet Nat) (m : HashMap T (List Nat)) (t : T) :=
  if t.k = .lam then keys else (m.getD t []).filter ks.contains

def fields (a : Evidence) : Fields :=
  select a.keys (HashSet.ofList a.keys) (childKeys a.kids)

def Covers (c : C) (q : Fields) :=
  ∀ t i, (i ∈ q t → i ∈ c.keys) ∧ (i ∈ c.keys → c.kid t i ≠ [] → i ∈ q t)

theorem covers (a : Evidence) : Covers a.table (fields a) := by
  intro t i
  simp only [fields,select,Evidence.table]
  by_cases k : t.k = .lam
  · simp [k];exact fun a _ => a
  simp only [if_neg k,List.mem_filter,HashSet.contains_ofList,List.contains_iff_mem]
  refine ⟨fun h => h.2,fun h e => ⟨?_,h⟩⟩
  exact childKeys_hit _ t i _ ((get_row a.kids (t,i)).resolve_left e)

theorem narrow {c : C} {q : Fields} (h : Covers c q) (t : T) (f : Nat → Test)
    (empty : ∀ i, c.kid t i = [] → (f i).ok = true) :
    (each (q t) f).ok = (each c.keys f).ok := by
  apply Bool.eq_iff_iff.mpr
  rw [each_ok,each_ok]
  refine ⟨fun a i e => ?_,fun a i e => a i ((h t i).1 e)⟩
  by_cases z : c.kid t i = []
  · exact empty _ z
  exact a i ((h t i).2 e z)

def copyFields (c : C) (q : Fields) (t : T) :=
  if t.k = .lam then (c.captures t.site).filter c.keys.contains else q t

theorem copyFields_ok {c q} (h : Covers c q) (t i) (k : c.kid t i ≠ []) :
    i ∈ copyFields c q t ↔ i ∈ c.keys ∧ c.allowed t i = true := by
  by_cases b : t.k = .lam
  · simp [copyFields,C.allowed,b,and_comm]
  · simp [copyFields,C.allowed,b]
    exact ⟨(h t i).1,fun e => (h t i).2 e k⟩

def sparseCopies (c : C) (q : Fields) :=
  let known := HashSet.ofList c.copies
  each c.copies fun z =>
    one (decide (z.1.h.length < c.d)) &&&? each (copyFields c q z.1) fun i =>
      each (c.kid z.1 i) fun t =>
        one (known.contains (t,z.2) && decide (t.up z.2 ∈ c.kid (z.1.up z.2) i))

theorem sparseCopies_eq {c q} (h : Covers c q) : (sparseCopies c q).ok = (copies c).ok := by
  apply Bool.eq_iff_iff.mpr
  simp only [sparseCopies,each_ok,both_ok,one_ok,Bool.and_eq_true,HashSet.contains_ofList,
    List.contains_iff_mem,decide_eq_true_eq,copies_ok,copiesOK,cp]
  apply forall_congr';intro z;apply forall_congr';intro _
  apply and_congr_right;intro _
  constructor
  · intro a i e b t m
    exact a i ((copyFields_ok h _ _ (List.ne_nil_of_mem m)).mpr ⟨e,b⟩) t m
  · intro a i e t m
    obtain ⟨b,f⟩ := (copyFields_ok h _ _ (List.ne_nil_of_mem m)).mp e
    exact a i b f t m

def sparseMerges (c : C) (q : Fields) := each c.merges fun z => each (q z.2) fun i =>
  sub (c.kid z.2 i) (c.kid z.1 i) &&&?
  each (c.kid z.1 i) fun x => each (c.kid z.2 i) fun y =>
    one (decide (x.k = K.obj → y.k = K.obj → (x,y) ∈ c.merges))

theorem sparseMerges_eq {c q} (h : Covers c q) : (sparseMerges c q).ok = (merges c).ok := by
  apply Bool.eq_iff_iff.mpr
  rw [sparseMerges,merges,each_ok,each_ok]
  apply forall_congr';intro z;apply forall_congr';intro _
  rw [narrow h]
  intro i e;simp [e,C.sub]

def call (P : Program) (c : C) (u : Port) (q : Fields) (f a : T) : Test :=
  let r := c.ret f a
  match f.k with
  | .lam =>
    let b := P f.site
    one (decide (b.body.units ≤ f.w)) &&&? group c f (a::u) b.pat [.one [a]] &&&?
    walk c (some f) (b.body.label f.h) (.one (c.res b.out f.h)) &&&? sub (c.res b.out f.h) r
  | .obj => each (q f) fun i => each (c.kid f i) fun g =>
    if i = 0 then link c g a r else one (decide (g ∈ r))
  | .map => one (decide (StartOK c f a))
  | .part => if a.k = .arr then iterate c f a else one true
  | .fold => saveFold P c f a
  | .reducer => if a.k = .arr ∧ a.w = 2 then foldCheck c f a else one true
  | .filter => one (decide (FilterStart c f a))
  | .select => if a.k = .arr then screen c f a else one true
  | .cond => if a.k = .arr ∧ a.w = 3 then sub (c.kid a 1) r &&&? sub (c.kid a 2) r else one true
  | .merge => if a.k = .arr ∧ a.w = 2 then
      each (c.kid a 0) fun x => each (c.kid a 1) fun y =>
        one (decide (x.k = K.obj → y.k = K.obj → (x,y) ∈ c.merges ∧ x ∈ r))
    else one true
  | .test => one (decide (fresh f.h.length ∈ r))
  | _ => one true

theorem call_eq (P a f x) :
    (call P a.table (pool a) (fields a) f x).ok = (Depth.Fast.call P a f x).ok := by
  unfold call Depth.Fast.call
  cases f.k <;> try rfl
  apply narrow (covers a)
  intro i e;simp [e]

def verify (s : Source) (d : Nat) (ev : Evidence) : Test :=
  let c := table ev
  let u := pool ev
  let q := select ev.keys (HashSet.ofList ev.keys) (childKeys ev.kids)
  one (decide (c.n ≤ s.size ∧ s.expr.units ≤ s.size ∧ c.d = d)) &&&?
  (sparseCopies c q &&&? sparseMerges c q &&&? each c.calls (fun z => call s.program c u q z.1 z.2)) &&&?
  walk c none (s.expr.label []) (.one ev.root)

theorem verify_eq (s d ev) : (verify s d ev).ok = (Depth.Fast.verify s d ev).ok := by
  unfold verify
  rw [show select ev.keys (HashSet.ofList ev.keys) (childKeys ev.kids) = fields ev from rfl]
  apply Bool.eq_iff_iff.mpr
  simp only [table_eq,Depth.Fast.verify,both_ok,each_ok,call_eq,
    sparseCopies_eq (covers ev),sparseMerges_eq (covers ev)]

def check (e : Expr) (d : Nat) (ev : Evidence) : Bool :=
  e.uses.isEmpty && decide e.positions.Nodup && e.wf && (verify e.lower d ev).ok

theorem check_eq (e d ev) : check e d ev = Depth.check e d ev := by
  rw [check,verify_eq];rfl

def approved (keys : List String) (ds : Bridge.Bindings) (x : Bridge.E) (e : Expr) (d : Nat)
    (ev : Evidence) :=
  decide (inputSize ds x e ≤ allowanceFor (parsedSize ds x)) &&
    ((matchesTree keys ds x e).isSome && check e d ev)

def validate (r : Request) : Option (Bridge.Bindings × Bridge.E) := do
  let (ds,x) ← (Native.Text.parse r.text).toOption
  if inputSize ds x r.source ≤ allowanceFor r.text.utf8ByteSize then
    if approved r.keys ds x r.source r.depth r.evidence then some (ds,x) else none
  else none

theorem validate_eq (r) : validate r = Front.validate r := by
  simp only [validate,approved,Front.validate,Carry.approved,check_eq]

#print axioms check_eq
#print axioms validate_eq
end Carry.FastCheck
