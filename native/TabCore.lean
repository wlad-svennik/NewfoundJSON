import LayoutProof

/-!
An application-free alphabet for the *whole* named language. In each
delimited expression slot we feed the original TabGrammar stack one
column event per atom and one per binder. The entry for an object or
a cell is just a delimiter, with its child slots decoded separately.
Punctuation, names, patterns and scalar data are carried losslessly.
There is no way to put an E, a lambda body or an application in a leaf.
-/
namespace Native.Layout.Core
open Bridge

inductive Atom where
  | localName (x : String)
  | globalName (x : String)
  | scalar (k v : String)
  | primitive (op : String)
  | nil
  | object
  | cell (key : Option String)

inductive Glyph where
  | atom (a : Atom)
  | binder (p : P)

-- The numeric part is the actual number of tabs. Projection forgets only
-- lexical payloads. The binder/operand distinction and columns remain.
abbrev Row := Nat × Glyph
abbrev Slot := List Row
abbrev Page := List Slot

def event : Row → Line
  | (d,.atom _) => .var d []
  | (d,.binder _) => .lam d []

/-- Delimiters separate object and cell children from their parent slot.
    The parent itself uses concatenation for every application. -/
structure Doc where
  rows : Slot
  children : Page

def Doc.slots (a : Doc) := a.rows :: a.children

def printAt (d : Nat) : E → Doc
  | .v x => ⟨[(d,.atom (.localName x))],[]⟩
  | .g x => ⟨[(d,.atom (.globalName x))],[]⟩
  | .ref _ _ => ⟨[],[]⟩ -- linker-only, ruled out by Scoped
  | .lit k v => ⟨[(d,.atom (.scalar k v))],[]⟩
  | .fn op => ⟨[(d,.atom (.primitive op))],[]⟩
  | .nil => ⟨[(d,.atom .nil)],[]⟩
  | .obj fields => ⟨[(d,.atom .object)],(printAt (d+1) fields).slots⟩
  | .cell key x xs =>
    ⟨[(d,.atom (.cell key))], (printAt d x).slots ++ (printAt d xs).slots⟩
  | .lam p b =>
    let t := printAt (d+1) b
    ⟨(d+1,.binder p) :: t.rows,t.children⟩
  | .ap f x =>
    let l := printAt (d-1) f
    let r := printAt d x
    ⟨l.rows ++ r.rows,l.children ++ r.children⟩

/-- Tight left margin, including the children of delimited groups. -/
def margin : E → Nat
  | .ap f x => max (margin f + 1) (margin x)
  | .lam _ b | .obj b => margin b - 1
  | .cell _ x xs => max (margin x) (margin xs)
  | _ => 0

abbrev Pile := List (Int × E)

def popAtom (d : Int) (a : Atom) (s : Pile) : Option (E × Pile) :=
  match a,s with
  | .localName x,_ => some (.v x,s)
  | .globalName x,_ => some (.g x,s)
  | .scalar k v,_ => some (.lit k v,s)
  | .primitive op,_ => some (.fn op,s)
  | .nil,_ => some (.nil,s)
  | .object,(i,x)::rest =>
    if i = d+1 then some (.obj x,rest) else none
  | .cell k,(i,x)::(j,xs)::rest =>
    if i = d ∧ j = d then some (.cell k x xs,rest) else none
  | _,_ => none

def fill (d : Int) : Term → Slot → Pile → Option (E × Slot × Pile)
  | .var _, (_, .atom a)::rs, s => do
    let (x,s') ← popAtom d a s
    return (x,rs,s')
  | .lam _ b, (_, .binder p)::rs, s => do
    let (x,rs',s') ← fill (d+1) b rs s
    return (.lam p x,rs',s')
  | .app f x, rs, s => do
    let (g,rs',s') ← fill (d-1) f rs s
    let (y,rs'',s'') ← fill d x rs' s'
    return (.ap g y,rs'',s'')
  | _,_,_ => none

def readSlot (rs : Slot) (acc : Option Pile) : Option Pile := do
  let s ← acc
  let (d,t) ← parse (rs.map event)
  let (e,[],s') ← fill d t rs s | none
  return (d,e)::s'

def readPage (p : Page) : Option E := do
  let [(_,t)] ← p.foldr readSlot (some []) | none
  return t

def prints (d : Nat) (t : E) : Prop :=
  ∃ sh : Term, (printAt d t).rows.map event = emit d sh ∧
    ∀ (rs : Slot) (s : Pile),
      ∃ s', (printAt d t).children.foldr readSlot (some s) = some s' ∧
        fill d sh ((printAt d t).rows ++ rs) s' = some (t,rs,s)

theorem prints.slot {d t} (h : prints d t) (s : Pile) :
    (printAt d t).slots.foldr readSlot (some s) = some (((d : Int),t)::s) := by
  obtain ⟨sh,he,hf⟩ := h
  obtain ⟨s',hc,hs⟩ := hf [] s
  rw [List.append_nil] at hs
  simp [Doc.slots, readSlot, hc, he, parse_emit, hs]

theorem print_correct {g scope k e} (h : Scoped g scope k e) (d : Nat)
    (hd : margin e ≤ d) : prints d e := by
  induction h generalizing d with
  | localName | globalName | literal | primitive | nil =>
    exact ⟨.var [],rfl,fun _ s => ⟨s,rfl,rfl⟩⟩
  | lambda _ _ ih =>
    simp only [margin] at hd
    obtain ⟨sh,he,hf⟩ := ih (d+1) (by omega)
    refine ⟨.lam [] sh, ?_, ?_⟩
    · simp [printAt,event,he,emit]
    · intro rs s
      obtain ⟨s',hc,hs⟩ := hf rs s
      refine ⟨s',hc,?_⟩
      simp only [Int.natCast_add, Int.natCast_one] at hs
      simp [printAt,fill,hs]
  | object _ ih =>
    simp only [margin] at hd
    have h' := ih (d+1) (by omega)
    exact ⟨.var [],rfl,fun _ s =>
      ⟨_,h'.slot s,by simp [printAt,fill,popAtom]⟩⟩
  | cell _ _ i j =>
    simp only [margin, Nat.max_le] at hd
    refine ⟨.var [],rfl,?_⟩
    intro rs s
    simp only [printAt,List.foldr_append,(j d hd.2).slot,(i d hd.1).slot]
    exact ⟨_,rfl,by simp [fill,popAtom]⟩
  | @application _ _ _ arg _ _ i j =>
    simp only [margin, Nat.max_le] at hd
    have shift : ((d-1 : Nat) : Int) = (d : Int)-1 := by omega
    obtain ⟨f,hf,lf⟩ := i (d-1) (by omega)
    obtain ⟨x,hx,lx⟩ := j d hd.2
    refine ⟨.app f x, ?_, ?_⟩
    · simp [printAt,hf,hx,emit,shift]
    · intro rs s
      obtain ⟨s',cx,fx⟩ := lx rs s
      obtain ⟨s'',cf,ff⟩ := lf ((printAt d arg).rows ++ rs) s'
      rw [shift] at ff
      refine ⟨s'',?_,?_⟩
      · simp [printAt,List.foldr_append,cx,cf]
      · simp [printAt,fill,ff,fx]

theorem roundtrip {g scope k e} (h : Scoped g scope k e) (d : Nat)
    (hd : margin e ≤ d) : readPage (printAt d e).slots = some e := by
  simp [readPage,(print_correct h d hd).slot]

abbrev Book := List (String × Page) × Page
def printExpr (e : E) := (printAt (margin e) e).slots
def printProgram (ds : Bindings) (e : E) : Book :=
  (ds.map fun (n,t) => (n,printExpr t),printExpr e)

def readDefs : List (String × Page) → Option Bindings
  | [] => some []
  | (n,p)::ps => do return (n,← readPage p)::(← readDefs ps)

def readBook (b : Book) : Option (Bindings × E) := do
  return (← readDefs b.1,← readPage b.2)

theorem program_roundtrip {g ds e} (h : InOrder g ds e) :
    readBook (printProgram ds e) = some (ds,e) := by
  suffices readDefs (printProgram ds e).1 = some ds ∧
      readPage (printExpr e) = some e by
    unfold readBook
    rw [this.1]
    change (do return (← some ds,← readPage (printExpr e))) = _
    rw [this.2]
    rfl
  induction h with
  | result h => exact ⟨rfl,roundtrip h _ (Nat.le_refl _)⟩
  | define _ h _ ih =>
    refine ⟨?_,ih.2⟩
    simp only [printProgram,List.map_cons,readDefs,printExpr] at ih ⊢
    simp [ih.1,roundtrip h _ (Nat.le_refl _)]

#print axioms roundtrip
#print axioms program_roundtrip

end Native.Layout.Core
