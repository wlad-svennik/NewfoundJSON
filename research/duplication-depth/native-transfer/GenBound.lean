import ConvertSize

namespace Carry.Gen
open Depth.Fast (prepare prepareRate)
open Front (requestSize certificateSize)
open Bridge (E)
open Native.Text (parse parsedLimit)

def tableLimit (m d) := room m d + d+1
def outPrice (n m d) :=
  n+m+(annotation m+Front.numberSpace d+packedSize (tableLimit m d))

def dataBase (d : Nat) (x : E) :=
  let m := domain (bytes x)
  (saturate m d (rules (tree x).lower m)).1.getD []

/-- The guarded rule set reaches a fixed point. The final check remains
    authoritative, including for an obligation beyond the depth cap. -/
theorem stable (d : Nat) (x : E) :
    let m := domain (bytes x)
    let r := rules (tree x).lower m
    let ys := dataBase d x
    (saturate m d r).1 = some ys ∧ step m d r ys = ys ∧ Valid m d ys ∧
      (saturate m d r).2 ≤ inferencePrice m d := by
  obtain ⟨y,ok,v,st,time⟩ := inference d (Nat.le_trans (span_le _) (converted x).1)
  unfold dataBase
  dsimp only
  rw [ok]
  exact ⟨rfl,st,v,time⟩

theorem generated_size (d : Nat) (src : String) (x : E) :
    requestSize (proposeTree src d x).1 ≤ outPrice src.utf8ByteSize (domain (bytes x)) d := by
  let m := domain (bytes x)
  have r := converted x
  have v : Valid m d (dataBase d x) := (stable d x).2.2.1
  have c : Sized (dataBase d x) m d (tableLimit m d) := by
    have := v.size
    constructor
    · exact v
    all_goals unfold tableLimit room;omega
  have hw : (tree x).lower.size ≤ tableLimit m d := by
    have q := Nat.le_trans (Depth.lower_bound (tree x)) (show Depth.envelope (tree x).size ≤ Depth.envelope m from
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul r.1 r.1)) _)
    unfold tableLimit room;omega
  have hk := Nat.le_trans r.2.2 c.mem
  have y := packed c hw hk
  have u : ((keys x).map fun k => 1+k.utf8ByteSize).sum ≤ m :=
    Nat.le_trans (keys_size x).2 (by unfold m domain;omega)
  have z := Nat.le_trans (span_le (tree x)) (Nat.le_refl _)
  refine Nat.add_le_add (Nat.add_le_add_left u _) (Nat.add_le_add
    (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right z (Front.payload (tree x))) r.2.1) _) y)

/-- Price a complete scan when a rule projects a relation or tests
    membership. A projection can itself inspect one port per row.
    The last term covers repeated list appends in the rule tree. -/
def propagationCost (m d rows ticks : Nat) :=
  let u := 1+m+d+Depth.envelope m+rows
  128*(1+ticks)*(u*u*(1+tagSize (m+d+1))+1+ticks)

/-- Six filters and duplicate removal, then one projection per retained
    key. Include writing every occurrence of the resulting request. -/
def packingCost (m d rows out : Nat) :=
  64*(1+rows)*(1+rows)*(1+tagSize (m+d+1)) + out

/-- Include rescans of operands and let patterns in mixed arithmetic.
    Allow a full traversal per site, with scope and pattern scans and
    string comparisons at each visited node. -/
def buildCost (p m prep : Nat) :=
  64*(1+p+m)^5 + prep*Front.lookupRate m

def construction (src : String) (d p : Nat) (x : E) :=
  let r := proposeTree src d x
  let m := domain (bytes x)
  let rows := (dataBase d x).length
  buildCost p m (prepare (tree x)) + propagationCost m d rows r.2 +
    packingCost m d rows (requestSize r.1)

def treePrice (n d p m : Nat) :=
  buildCost p m (prepareRate m)+propagationCost m d (capacity m d) (inferencePrice m d)+
    packingCost m d (capacity m d) (outPrice n m d)

theorem build_mono {a b : Nat} (p m) (h : a ≤ b) : buildCost p m a ≤ buildCost p m b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem prop_mono {a b t u : Nat} (m d) (l : a ≤ b) (h : t ≤ u) :
    propagationCost m d a t ≤ propagationCost m d b u := by
  unfold propagationCost
  dsimp only
  repeat' first | poly_step | exact l | exact h

theorem packing_mono {a b t u : Nat} (m d) (l : a ≤ b) (h : t ≤ u) :
    packingCost m d a t ≤ packingCost m d b u := by
  unfold packingCost
  repeat' first | poly_step | exact l | exact h

theorem tree_time (src : String) (d p : Nat) (x : E) :
    construction src d p x ≤ treePrice src.utf8ByteSize d p (domain (bytes x)) := by
  let m := domain (bytes x)
  have a := Depth.Fast.prepare_time (Nat.le_trans (span_le _) (converted x).1)
  have r := (stable d x).2.2
  have b := r.1.size
  have t : (proposeTree src d x).2 ≤ inferencePrice (domain (bytes x)) d := r.2
  have z := generated_size d src x
  exact Nat.add_le_add (Nat.add_le_add (build_mono p m a) (prop_mono m d b t))
    (packing_mono m d b z)

def generationCost (fee : Bridge.Num.Q → Nat) (src : String) (d : Nat) :=
  Front.parserCost fee src+
  match parse src with
  | .error _ => 0
  | .ok (ds,x) => construction src d (parsedSize ds x) (wrap ds x)
def outputSize (src : String) (d : Nat) :=
  ((propose src d).map requestSize).getD 0

noncomputable def domainLimit (n : Nat) := domain (3*parsedLimit n)
noncomputable def maxOutput (n d : Nat) := outPrice n (domainLimit n) d
noncomputable def maxCost (F d n : Nat) :=
  Front.parserPrice F n+treePrice n d (parsedLimit n) (domainLimit n)

theorem capacity_mono {a b} (h : a ≤ b) (d) : capacity a d ≤ capacity b d := by
  unfold capacity tagCount letters
  repeat' first | exact h | poly_step | apply Nat.pow_le_pow_left

theorem increasing {f} (p : Work.Polynomial f) {a b} (h : a ≤ b) : f a ≤ f b := by
  induction p with
  | const => exact Nat.le_refl _
  | input => exact h
  | add _ _ u v => exact Nat.add_le_add u v
  | mul _ _ u v => exact Nat.mul_le_mul u v
  | pow k _ u => exact Nat.pow_le_pow_left u k

theorem tree_poly (n d p) : Work.Polynomial (fun m => treePrice n d p m) := by
  unfold treePrice buildCost propagationCost packingCost Front.lookupRate prepareRate
    Depth.Fast.headerRate Depth.Fast.shapeRate Depth.Fast.useRate inferencePrice
    roundPrice firePrice callPrice mapPrice filterPrice foldPrice callbackPrice rate joins invokePrice sendPrice scan
    outPrice packedSize shapeSize entrySize tagSize histSize annotation price tableLimit room
    Depth.envelope capacity tagCount letters
  dsimp only
  prove_poly

theorem out_poly (n d) : Work.Polynomial (fun m => outPrice n m d) := by
  unfold outPrice packedSize shapeSize entrySize tagSize histSize annotation price tableLimit room
    Depth.envelope capacity tagCount letters
  prove_poly

theorem out_mono {a b} (h : a ≤ b) (n d) : outPrice n a d ≤ outPrice n b d :=
  increasing (out_poly n d) h
theorem tree_mono {a b p q} (h : a ≤ b) (w : p ≤ q) (n d) :
    treePrice n d p a ≤ treePrice n d q b := by
  have u : Work.Polynomial (fun p => treePrice n d p b) := by
    unfold treePrice buildCost;prove_poly
  exact Nat.le_trans (increasing (tree_poly n d p) h) (increasing u w)

theorem generated {fee F} (hf : Bit.FormatBound fee F) (src d) :
    generationCost fee src d ≤ maxCost F d src.utf8ByteSize ∧
    outputSize src d ≤ maxOutput src.utf8ByteSize d := by
  unfold generationCost outputSize propose
  cases eq : parse src with
  | error =>
    exact ⟨Nat.add_le_add (Front.parse_time hf _) (Nat.zero_le _),Nat.zero_le _⟩
  | ok z =>
    obtain ⟨ds,x⟩ := z
    have p := (Native.Text.parser src).2 ds x eq
    have h : domain (bytes (wrap ds x)) ≤ domainLimit src.utf8ByteSize :=
      Nat.mul_le_mul_left 8 (Nat.add_le_add_right (Nat.le_trans (wrap_size ds x)
        (Nat.mul_le_mul_left _ p)) _)
    exact ⟨Nat.add_le_add (Front.parse_time hf _)
      (Nat.le_trans (tree_time _ _ _ _) (tree_mono h p _ _)),
      Nat.le_trans (generated_size d src (wrap ds x)) (out_mono h _ _)⟩
#print axioms generated
end Carry.Gen
