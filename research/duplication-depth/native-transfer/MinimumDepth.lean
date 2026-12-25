import DepthValidation

namespace Carry
open Depth

/-- Scan the copy obligations once. Each records the input history of a
    copy, so the required output depth is one larger. -/
def Quick.copyDepth (cs : List (T × Int)) : Nat :=
  cs.foldl (fun n z => max n (z.1.h.length + 1)) 0

/-- One bounded inference and one independent validation. No evaluation. -/
def Quick.minimum (src : String) (cap : Nat) : Option Nat :=
  (Quick.generate src cap).map (fun r => Quick.copyDepth r.evidence.copies)

namespace Minimum
open Gen
variable {src : String} {b d : Nat} {x : Bridge.E} {ds : Bridge.Bindings}

theorem fold_le (cs : List (T × Int)) (n : Nat) :
    cs.foldl (fun n z => max n (z.1.h.length + 1)) n ≤ b ↔ n ≤ b ∧ CopyFits b cs := by
  induction cs generalizing n with
  | nil => simp [CopyFits]
  | cons a cs ih =>
    simp only [List.foldl_cons,ih,Nat.max_le,CopyFits,List.forall_mem_cons,and_assoc]
    rfl

theorem peak_le {cs} : Quick.copyDepth cs ≤ b ↔ CopyFits b cs := by
  rw [Quick.copyDepth,fold_le];simp

theorem retained {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    a ∈ unique xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [unique]
    rcases List.mem_cons.mp h with rfl|e
    · split <;> simp_all
    · split
      · exact ih e
      · exact .tail _ (ih e)

def copies (s : DB) := ids s .copy (fun r => (r.x,r.index))

theorem clear_of_fits {s} (h : CopyFits b (copies s)) (m) : Clear m b s := by
  intro r hr rel _
  exact h (r.x,r.index) (retained (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [rel]⟩,rfl⟩))

set_option synthInstance.maxSize 512 in
theorem accepted_fits {r : Request} (h : Quick.generate src b = some r) :
    CopyFits b r.evidence.copies := by
  have ok := extract (Quick.certificate_sound h).2.2.1
  unfold verify accept at ok
  have v := of_decide_eq_true ok
  exact fun z hz => Nat.lt_of_lt_of_le (v.2.2.2.1.1 z hz).1 (Nat.le_of_eq v.2.2.1)

theorem parsed (p : Native.Text.parse src = .ok (ds,x)) (i : Nat) :
    Quick.generate src i =
      let r := (proposeTree src i (wrap ds x)).1
      if (Front.validate r).isSome then some r else none := by
  rw [Quick.generate_eq]
  simp only [generate,propose,p,Except.toOption,bind,Option.bind,pure]

/-- Expose the table in a successful run without assuming that parsing
    or validation succeeded for any other bound. -/
theorem success {r : Request} (h : Quick.generate src b = some r) :
    ∃ ds x, Native.Text.parse src = .ok (ds,x) ∧
      (Front.validate (proposeTree src b (wrap ds x)).1).isSome = true ∧
      r = (proposeTree src b (wrap ds x)).1 := by
  obtain ⟨ds,x,p,_⟩ := (Quick.certificate_sound h).2.2.2
  rw [parsed p] at h
  dsimp only at h
  split at h
  · exact ⟨ds,x,p,by assumption,(Option.some.inj h).symm⟩
  · contradiction

theorem raise_cap (le : b ≤ d) {r : Request} (h : Quick.generate src b = some r) :
    ∃ t, Quick.generate src d = some t ∧ t.evidence.copies = r.evidence.copies := by
  obtain ⟨ds,x,p,ok,rfl⟩ := success h
  have c : CopyFits b (copies (dataBase b (wrap ds x))) := accepted_fits h
  have eq := agree (x:=wrap ds x) le (.inl (clear_of_fits c _))
  have same : copies (dataBase d (wrap ds x)) = copies (dataBase b (wrap ds x)) := congrArg copies eq.symm
  rw [eq] at c
  rw [parsed p]
  dsimp only
  rw [← validate_same src _ le eq c,if_pos ok]
  exact ⟨_,rfl,same⟩

theorem lower_cap (le : b ≤ d) {r : Request} (h : Quick.generate src d = some r)
    (fits : CopyFits b r.evidence.copies) : (Quick.generate src b).isSome = true := by
  obtain ⟨ds,x,p,ok,rfl⟩ := success h
  have c : CopyFits b (copies (dataBase d (wrap ds x))) := fits
  have eq := agree (x:=wrap ds x) le (.inr (clear_of_fits c _))
  rw [parsed p]
  dsimp only
  rw [validate_same src _ le eq fits,if_pos ok]
  rfl

end Minimum

namespace Quick
open Minimum
variable {src : String} {cap k : Nat}

/-- The reported depth is the exact acceptance threshold over *all*
    natural-number bounds, including bounds above the chosen cap. -/
theorem minimum_exact (h : minimum src cap = some k) :
    k ≤ cap ∧ ∀ b, (generate src b).isSome = true ↔ k ≤ b := by
  obtain ⟨r,ok,rfl⟩ := Option.map_eq_some.mp h
  have l := peak_le.mpr (accepted_fits ok)
  refine ⟨l,fun b => ?_⟩
  rcases Nat.le_total b cap with le|le
  · constructor
    · intro g
      obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp g
      obtain ⟨a,ha,eq⟩ := raise_cap le ht
      rw [ok] at ha
      cases ha
      rw [eq]
      exact peak_le.mpr (accepted_fits ht)
    · exact fun hk => lower_cap le ok (peak_le.mp hk)
  · obtain ⟨t,ht,_⟩ := raise_cap le ok
    exact iff_of_true (Option.isSome_iff_exists.mpr ⟨t,ht⟩) (Nat.le_trans l le)

/-- A refusal rules out every smaller bound, including zero. -/
theorem minimum_none : minimum src cap = none ↔
    ∀ b ≤ cap, generate src b = none := by
  unfold minimum
  constructor
  · intro h b le
    cases g : generate src b with
    | none => rfl
    | some r =>
      obtain ⟨_,a,_⟩ := raise_cap le g
      rw [a] at h;contradiction
  · intro e;rw [e cap (Nat.le_refl _)];rfl

#print axioms minimum_exact
#print axioms minimum_none
end Quick
end Carry
