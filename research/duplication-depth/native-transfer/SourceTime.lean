import GenBound

namespace Carry.Gen
open Work (Polynomial)
open Native.Text (parse parsedLimit atomRate limit)


/-- Number of distinct facts. Only the exponent of the history alphabet
    depends on the depth. No product of independent program paths. -/
theorem fact_order (d) : Work.Order (fun m => capacity m d) (7+3*d) := by
  unfold capacity tagCount letters
  prove_order
  simp <;> omega

theorem output_poly (d) : Polynomial (fun n => maxOutput n d) := by
  unfold maxOutput domainLimit domain parsedLimit atomRate limit outPrice
    packedSize shapeSize entrySize tagSize histSize annotation price tableLimit room
    Depth.envelope capacity tagCount letters
  prove_poly

theorem generation_poly (F d) : Polynomial (fun n => maxCost F d n) := by
  unfold maxCost
  apply Polynomial.add (Front.parse_poly F)
  unfold domainLimit domain parsedLimit atomRate limit treePrice buildCost propagationCost
    packingCost Front.lookupRate Depth.Fast.prepareRate Depth.Fast.headerRate
    Depth.Fast.shapeRate Depth.Fast.useRate inferencePrice roundPrice firePrice callPrice mapPrice filterPrice foldPrice callbackPrice
    rate joins invokePrice sendPrice scan outPrice packedSize shapeSize entrySize
    tagSize histSize annotation price tableLimit room Depth.envelope capacity tagCount letters
  dsimp only
  prove_poly

/-- A bound on the actual proposal before checking it. Covers every
    source string including parsing failures and depth violations. -/
theorem generation_polynomial (fee : Bridge.Num.Q → Nat) (d : Nat) :
    ∃ P, Polynomial P ∧ ∀ src, generationCost fee src d + outputSize src d ≤ P src.utf8ByteSize := by
  obtain ⟨F,h⟩ := Bit.format_bound fee
  exact ⟨_,Polynomial.add (generation_poly F d) (output_poly d),fun s =>
    Nat.add_le_add (generated h s d).1 (generated h s d).2⟩

def checking (fee : Bridge.Num.Q → Nat) (src : String) (d : Nat) :=
  ((propose src d).map (Front.cost fee)).getD 0
def certifyCost (fee : Bridge.Num.Q → Nat) (src : String) (d : Nat) :=
  generationCost fee src d + checking fee src d

theorem certification_polynomial (fee : Bridge.Num.Q → Nat) (d : Nat) :
    ∃ P, Polynomial P ∧ ∀ src, certifyCost fee src d ≤ P src.utf8ByteSize := by
  obtain ⟨F,h⟩ := Bit.format_bound fee
  obtain ⟨K,k⟩ := Front.front_end fee
  have poly := Polynomial.mul (Polynomial.const K)
    (Polynomial.pow 11 (Polynomial.add (output_poly d) (Polynomial.const 1)))
  refine ⟨_,Polynomial.add (generation_poly F d) poly,fun src => ?_⟩
  obtain ⟨a,b⟩ := generated h src d
  apply Nat.add_le_add a
  unfold checking
  unfold outputSize at b
  cases eq : propose src d with
  | none => exact Nat.zero_le _
  | some r =>
    rw [eq] at b
    exact Nat.le_trans (k r).2 (Nat.mul_le_mul_left K (Nat.pow_le_pow_left
      (Nat.add_le_add_right (show Front.requestSize r ≤ maxOutput src.utf8ByteSize d from b) 1) _))

theorem same_input {s d r} (p : propose s d = some r) : r.text = s ∧ r.depth = d := by
  unfold propose at p
  cases e : parse s with
  | error => rw [e] at p;contradiction
  | ok z => rcases z with ⟨ds,x⟩;rw [e] at p;cases p;exact ⟨rfl,rfl⟩

theorem certificate_sound {s d r} (h : generate s d = some r) :
    r.text = s ∧ r.depth = d ∧ Depth.check r.source d r.evidence = true ∧
    ∃ ds x, parse s = .ok (ds,x) ∧ Aligned ds x r.source := by
  unfold generate at h
  cases eq : propose s d with
  | none => rw [eq] at h;contradiction
  | some v =>
    rw [eq] at h
    simp only [bind,Option.bind] at h
    split at h
    · rename_i ok
      cases h
      obtain ⟨t,z⟩ := same_input eq
      refine ⟨t,z,?_⟩
      unfold Front.validate at ok
      rw [t,z] at ok
      cases e : parse s with
      | error => rw [e] at ok;contradiction
      | ok pair =>
        rcases pair with ⟨ds,x⟩
        rw [e] at ok
        simp only [Except.toOption,bind,Option.bind] at ok
        split at ok
        · split at ok
          · rename_i good
            obtain ⟨_,m,c⟩ := approved_sound good
            exact ⟨c,ds,x,rfl,m⟩
          · contradiction
        · contradiction
    · contradiction

theorem execution {s d ans} (p : run s d = some ans) :
    Native.evalText s = ans ∧ (countedText s).erase = ans ∧
    ∃ ds x, parse s = .ok (ds,x) ∧
      Measured (countedText s) (allowanceFor (parsedSize ds x)) d := by
  unfold run at p
  cases eq : propose s d with
  | none => rw [eq] at p;contradiction
  | some r =>
    obtain ⟨t,z⟩ := same_input eq
    rw [eq] at p
    simp only [bind,Option.bind,t,z] at p
    obtain ⟨ok,e,ds,x,a,_,_,m,_⟩ := checked_transfer p
    exact ⟨ok,e,ds,x,a,m⟩

def work (fee : Bridge.Num.Q → Nat) (s : String) (d : Nat) (pretty : Bool) :=
  certifyCost fee s d +
  match run s d,parse s with
  | some answer,.ok (ds,x) =>
    Work.schedule fee ds x (countedText s) + (Work.output pretty answer).2
  | _,_ => 0

/-- No producer premise, external line, decoded evidence or acceptance
    assumption. On an unsuccessful attempt all front-end work is charged. -/
theorem source_polynomial (fee : Bridge.Num.Q → Nat) (d : Nat) :
    ∃ P, Polynomial P ∧ ∀ s pretty, work fee s d pretty ≤ P s.utf8ByteSize ∧
      ∀ ans, run s d = some ans → Native.evalText s = ans ∧
        (Work.output pretty ans).1 = Native.process s false pretty := by
  obtain ⟨F,h⟩ := Bit.format_bound fee
  obtain ⟨K,k⟩ := Work.combined_order F d
  obtain ⟨P,hp,c⟩ := certification_polynomial fee d
  have l : Polynomial (fun n => K*(parsedLimit n+1)^(89+36*d)) := by
    unfold parsedLimit atomRate limit
    prove_poly
  refine ⟨_,Polynomial.add hp l,?_⟩
  intro s pretty
  unfold work
  cases eq : run s d with
  | none =>
    exact ⟨Nat.add_le_add (c s) (by cases parse s <;> exact Nat.zero_le _),by intro _ g;contradiction⟩
  | some ans =>
    obtain ⟨ok,er,ds,x,a,m⟩ := execution eq
    have out := Work.output_ok pretty ok er m
    rw [a]
    refine ⟨Nat.add_le_add (c s) ?_,by intro b z;cases z;exact ⟨ok,out.1⟩⟩
    exact Nat.le_trans (Nat.add_le_add (Work.scheduled h m ds x) out.2)
      (Nat.le_trans (k _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right ((Native.Text.parser s).2 ds x a) 1) _)))

#print axioms fact_order
#print axioms generation_polynomial
#print axioms certification_polynomial
#print axioms certificate_sound
#print axioms source_polynomial
end Carry.Gen
