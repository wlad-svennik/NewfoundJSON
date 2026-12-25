import Payload
namespace Depth
deriving instance DecidableEq for E, Pat, Code
end Depth
namespace Carry
open Bridge
open Depth (Pattern Expr)
abbrev Proof (p : Prop) := Option (Subtype (fun _ : Unit => p))

mutual
def patt (q : Pattern) (p : P) : Proof (Patt p q) :=
  match q,p with
  | .name x,.lo y => if h : x = y then some ⟨(), by subst x; exact .lo⟩ else none
  | .name x,.hi y => if h : x = y then some ⟨(), by subst x; exact .hi⟩ else none
  | .tuple n ps, t => do
    let ⟨_,h⟩ ← spine ps t 0 n
    return ⟨(),.tuple h⟩
  | _,_ => none
def spine (q : Pattern) (p : P) (i n : Nat) : Proof (Spine p i n q) :=
  match q,p,n with
  | .endp,.nil,0 => some ⟨(),.nil⟩
  | .next j a b,.cons x y,n+1 => do
    if h : i = j then
      let ⟨_,l⟩ ← patt a x
      let ⟨_,r⟩ ← spine b y (i+1) n
      return ⟨(),by subst j;exact .cons l r⟩
    else none
  | _,_,_ => none
end

abbrev Scope := String → Bool
def extend (s : Scope) (p : P) : Scope := fun z => if z ∈ names p then true else s z
def resolve (s : Scope) (σ : Defs) : Local := fun z =>
  if s z then .v z else .ref z (σ z)
theorem deeper (s p σ) :
    resolve (extend s p) σ = shadow (names p) (resolve s σ) := by
  funext z
  by_cases hz : z ∈ names p <;> simp [resolve,extend,shadow,hz]

def linkFb (σ : Defs) (fb : Fallback) : Fallback :=
  fb.map fun (p,b) => (p,link σ b)
def linkMode (σ : Defs) : Mode → Mode
  | .fields fb => .fields (linkFb σ fb)
  | m => m
def linkFields (σ : Defs) (xs : Fields) := xs.map fun (k,v) => (k,link σ v)
theorem fieldsLink (σ xs) : link σ (fields xs) = fields (linkFields σ xs) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => exact congrArg (E.cell (some z.1) (link σ z.2)) ih
theorem tableLink (σ xs fb) :
    link σ (table xs fb) = table (linkFields σ xs) (linkFb σ fb) := by
  cases fb <;> simp [link,table,linkFb,fieldsLink]
theorem arrayLink (σ xs) : link σ (arr xs) = arr (xs.map (link σ)) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => exact congrArg (E.cell none (link σ z)) ih

def Rel (L : Layout) (s : Scope) (m : Mode) (u : Expr) (x : E) :=
  ∀ σ, Shape L (resolve s σ) (linkMode σ m) u (link σ x)

def relate (L : Layout) (s : Scope) (m : Mode) (u : Expr) (x : E) : Proof (Rel L s m u x) :=
  match u,m,x with
  | .var i z,.tm,.v y =>
    if h : z = y ∧ s z = true ∧ z.utf8ByteSize ≤ L.cap then
      some ⟨(),by
        intro σ;obtain ⟨rfl,e,k⟩ := h
        have q : link σ (.v z) = resolve s σ z := by simp [resolve,e,link]
        rw [q];exact .var k⟩
    else none
  | .var i z,.tm,.g y =>
    if h : z = y ∧ s z = false ∧ z.utf8ByteSize ≤ L.cap then
      some ⟨(),by
        intro σ;obtain ⟨rfl,e,k⟩ := h
        have q : link σ (.g z) = resolve s σ z := by simp [resolve,e,link]
        rw [q];exact .var k⟩
    else none
  | .atom _ _,.tm,.lit k v =>
    if h : width (.lit k v) ≤ L.cap then some ⟨(),fun _ => .atom h⟩ else none
  | .prim _ k,.tm,.fn op =>
    if h : Builtin L op ∧ k = cat op then some ⟨(),by rw [h.2];exact fun _ => .prim h.1⟩ else none
  | .lam i q b,.tm,.lam p r => do
    if h : (names p).Nodup ∧ L.prog i = code q b ∧ q.size+b.size ≤ L.cap ∧ patternWidth p ≤ L.cap then
      let ⟨_,hp⟩ ← patt q p
      let ⟨_,body⟩ ← relate L (extend s p) .tm b r
      return ⟨(),fun σ => .lam hp h.1 h.2 (by rw [← deeper]; exact body σ)⟩
    else none
  | .app _ a b,.tm,.ap x y => do
    let ⟨_,l⟩ ← relate L s .tm a x
    let ⟨_,r⟩ ← relate L s .tm b y
    return ⟨(),fun σ => .app (l σ) (r σ)⟩
  | .arith _ a b,.tm,.ap (.fn o) y => do
    if h : o = "neg" then
      match b with
      | .atom j 0 =>
        let ⟨_,z⟩ ← relate L s .tm a y
        return ⟨(),by subst o;exact fun σ => .neg (z σ)⟩
      | _ => none
    else if h : Bin o then
      match y with
      | .cell none v (.cell none w .nil) =>
        let ⟨_,l⟩ ← relate L s .tm a v
        let ⟨_,r⟩ ← relate L s .tm b w
        return ⟨(),fun σ => .bin h (l σ) (r σ)⟩
      | _ => none
    else none
  | .array _ n a,.tm,y => do
    let ⟨xs,e⟩ ← Native.asArray y
    if n != xs.length then none else
      let ⟨_,r⟩ ← relate L s (.items 0) a y
      return ⟨(),by
        subst y;intro σ;have g := r σ
        rw [arrayLink] at g ⊢; exact .array g⟩
  | .obj _ a,.tm,y => do
    let ⟨(xs,fb),e⟩ ← Native.asTable y
    let ⟨_,r⟩ ← relate L s (.fields fb) a (fields xs)
    return ⟨(),by
      subst y;intro σ;have g := r σ
      rw [fieldsLink] at g;rw [tableLink]; exact .obj g⟩
  | .nil,.items _,.nil => some ⟨(),fun _ => .nil⟩
  | .cell i a b,.items j,.cell none y z => do
    if h : i = j then
      let ⟨_,l⟩ ← relate L s .tm a y
      let ⟨_,r⟩ ← relate L s (.items (i+1)) b z
      return ⟨(),by subst j; exact fun σ => .item (l σ) (r σ)⟩
    else none
  | .nil,.fields none,.nil => some ⟨(),fun _ => .empty⟩
  | .cell 0 a .nil,.fields (some (p,b)),.nil => do
    let ⟨_,r⟩ ← relate L s .tm a (.lam p b)
    return ⟨(),fun σ => .fallback (r σ)⟩
  | .cell i a b,.fields fb,.cell (some k) y z => do
    if h : i = L.key k ∧ k.utf8ByteSize ≤ L.cap then
      let ⟨_,l⟩ ← relate L s .tm a y
      let ⟨_,r⟩ ← relate L s (.fields fb) b z
      return ⟨(),by rw [h.1]; exact fun σ => .field h.2 (l σ) (r σ)⟩
    else none
  | _,_,_ => none
termination_by structural u
end Carry
