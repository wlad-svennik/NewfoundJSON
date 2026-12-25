import Examples
/- A proof-producing driver for the arithmetic and map examples. It chooses
   one admissible bit width for arithmetic. No part of the general
   preservation or termination theorem depends on these choices. -/
namespace Depth.Witness

def remove (i : Nat) (s : E) : Option {r : E × E // Take i s r.1 r.2} :=
  match s with
  | .pair k v xs =>
    if he : k = i then by
      subst k
      exact some ⟨(v,xs),.here⟩
    else do
      let ⟨(a,b),h⟩ ← remove i xs
      return ⟨(a,.pair k v b),.skip h⟩
  | _ => none

def plug (s : E) (e : E) : Option {r : E × E // Fill s e r.1 r.2} :=
  match e with
  | .hole i => do
    let ⟨r,h⟩ ← remove i s
    return ⟨r,.hole h⟩
  | .nil => some ⟨(.nil,s),.nil⟩
  | .node f b fs => do
    let ⟨(gs,t),h⟩ ← plug s fs
    return ⟨(.node f b gs,t),.node h⟩
  | .pair i a b => do
    let ⟨(x,m),p⟩ ← plug s a
    let ⟨(y,t),q⟩ ← plug m b
    return ⟨(.pair i x y,t),.pair p q⟩
  | .app i j h a b => do
    let ⟨(x,m),p⟩ ← plug s a
    let ⟨(y,t),q⟩ ← plug m b
    return ⟨(.app i j h x y,t),.app p q⟩
  | .screen .. => none -- runtime only
  | .invoke f g a b => do
    let ⟨(x,m),p⟩ ← plug s a
    let ⟨(y,t),q⟩ ← plug m b
    return ⟨(.invoke f g x y,t),.invoke p q⟩
  | .arith i j h a b => do
    let ⟨(x,m),p⟩ ← plug s a
    let ⟨(y,t),q⟩ ← plug m b
    return ⟨(.arith i j h x y,t),.arith p q⟩

def bindArgs (p : Pat) (a s : E) : Option {u // Bind p a s u} :=
  match p, a with
  | .bind _, _ => some ⟨_, .leaf⟩
  | .endp, .nil => some ⟨_,.endp⟩
  | .tuple w ps, .node t _ xs => do
    if h : t.k = K.arr ∧ t.w = w then
      let ⟨u,hu⟩ ← bindArgs ps xs s
      return ⟨u,.unpack h.1 h.2 hu⟩
    else none
  | .next i p ps, .pair j x xs =>
    if e : i = j then by
      subst j
      exact do
        let ⟨t,ht⟩ ← bindArgs p x s
        let ⟨u,hu⟩ ← bindArgs ps xs t
        return ⟨u,.next ht hu⟩
    else none
  | _, _ => none
termination_by structural p

def walk (a g : T) (v xs : E) : Option {ys // Walk a g v xs ys} :=
  match xs with
  | .nil => some ⟨_,.nil⟩
  | .pair _ (.node ..) r => do
    let ⟨_,h⟩ ← walk a g v r
    return ⟨_,.next h⟩
  | _ => none

def applyNode (p : Program) (f : T) (x : Nat) (fs : E) (a : T) (y : Nat) (xs : E) :
    Option {z // Call p f x fs a y xs z} := do
  if h : f.k = K.lam ∧ fs.data = true ∧ xs.data = true then
    let ⟨u,b⟩ ← bindArgs (p f.site).pat (.node a y xs) fs
    let ⟨(z,_),g⟩ ← plug u ((p f.site).body.label f.h)
    return ⟨z,.beta h.1 h.2.1 h.2.2 b g⟩
  else if t : f.k = K.map then
    return ⟨_,.start t⟩
  else if q : f.k = K.part ∧ a.k = K.arr then
    match fs with
    | .pair 0 (.node g b gs) .nil =>
      if k : gs.data = true then
        let ⟨_,r⟩ ← walk a g (.node g b gs) xs
        return ⟨_,.iter q.1 q.2 k r⟩
      else none
    | _ => none
  else none

def step (p : Program) (t : E) : Option {u // Step p t u} :=
  match t with
  | .node _ _ fields => do
    let ⟨_,h⟩ ← step p fields
    return ⟨_,.fields h⟩
  | .pair _ a r =>
    match step p a with
    | some ⟨_,h⟩ => some ⟨_,.head h⟩
    | none => do
      let ⟨_,h⟩ ← step p r
      return ⟨_,.tail h⟩
  | .app _ _ _ a b =>
    match step p a with
    | some ⟨_,s⟩ => some ⟨_,.func s⟩
    | none =>
      match step p b with
      | some ⟨_,s⟩ => some ⟨_,.arg s⟩
      | none =>
        match a,b with
        | .node f x fs, .node g y gs => do
          let ⟨_,r⟩ ← applyNode p f x fs g y gs
          return ⟨_,.dispatch r⟩
        | _,_ => none
  | .invoke f a (.node f' x fs) (.node a' y ys) =>
    if h : f = f' ∧ a = a' then by
      obtain ⟨rfl,rfl⟩ := h
      exact do
        let ⟨_,r⟩ ← applyNode p f x fs a y ys
        return ⟨_,.mapped r⟩
    else none
  | .arith _ _ _ a b =>
    match step p a with
    | some ⟨_,s⟩ => some ⟨_,.left s⟩
    | none =>
      match step p b with
      | some ⟨_,s⟩ => some ⟨_,.right s⟩
      | none =>
        match a,b with
        | .node _ x _, .node _ y _ =>
          some ⟨_,.scalar (Nat.le_refl (1+x+y))⟩
        | _,_ => none
  | _ => none
termination_by structural t

def trace (p : Program) (t : E) (m : Nat) : Option {u // Run p t m u} :=
  match m with
  | 0 => some ⟨_,.start t⟩
  | n+1 => do
    let ⟨v,r⟩ ← trace p t n
    let ⟨_,s⟩ ← step p v
    return ⟨_,.next r s⟩

def dataAt (e : Expr) (m : Nat) : Bool :=
  match trace e.lower.program (e.skeleton.label []) m with
  | some ⟨v,_⟩ => v.data
  | none => false

theorem reached {e : Expr} {m} (h : dataAt e m = true) :
    ∃ v, Run e.lower.program (e.skeleton.label []) m v ∧ v.data = true := by
  unfold dataAt at h
  split at h
  · rename_i v r _
    exact ⟨v,r,h⟩
  · contradiction


set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
theorem four_trace : ∃ v, Run Four.src.lower.program
    (Four.src.skeleton.label []) 18 v ∧ v.data = true :=
  reached (e := Four.src) (m := 18) (by decide +kernel)

theorem cells_trace : ∃ v, Run Cells.src.lower.program
    (Cells.src.skeleton.label []) 16 v ∧ v.data = true :=
  reached (e := Cells.src) (m := 16) (by decide +kernel)

/-- Test both items, discard the first and move the second to index 0.
    Expose the copied tag and the exact output width in the conclusion. -/
theorem filter_trace : Run Filtered.src.lower.program (Filtered.src.skeleton.label []) 5
    (.node ⟨.arr,3,[],1⟩ 0 (.pair 0 (.node (sc 1) 0 .nil) .nil)) := by
  have s := Run.start (P:=Filtered.src.lower.program) (Filtered.src.skeleton.label [])
  have a := s.next (.func (.dispatch (.predicate rfl)))
  have b := a.next (.dispatch (.filter rfl rfl rfl rfl
    (.next (.next .nil)) (.drop (.keep .nil))))
  have c := b.next (.testing (.head (.mapped (.test rfl))))
  have d := c.next (.testing (.tail (.head (.mapped (.test rfl)))))
  exact d.next (.release rfl)

/-- Both turns consume the preceding accumulator. The six steps are saving
    the callback, expanding the fold and two beta/arithmetic pairs. -/
theorem product_trace : Run Product.src.lower.program (Product.src.skeleton.label []) 6
    (.node (sc 1) 2 .nil) := by
  have s := Run.start (P:=Product.src.lower.program) (Product.src.skeleton.label [])
  have a := s.next (.func (.dispatch (.save rfl)))
  have b := a.next (.dispatch (.fold rfl rfl rfl rfl rfl (.next (.next .nil))))
  have c := b.next (.input (.fields (.head (.mapped (.beta rfl rfl rfl
    (.unpack rfl rfl (.next .leaf (.next .leaf .endp)))
    (.arith (.hole (.skip .here)) (.hole .here)))))))
  have d := c.next (.input (.fields (.head (.scalar (z:=1) (by decide)))))
  have e := d.next (.mapped (.beta rfl rfl rfl
    (.unpack rfl rfl (.next .leaf (.next .leaf .endp)))
    (.arith (.hole (.skip .here)) (.hole .here))))
  exact e.next (.scalar (by decide))

#print axioms product_trace
#print axioms filter_trace
#print axioms four_trace
#print axioms cells_trace
end Depth.Witness
