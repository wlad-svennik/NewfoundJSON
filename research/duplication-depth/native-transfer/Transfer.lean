import AdditiveRun
namespace Carry
open Clock Bridge
open Depth (W Expr)

def volume (n d : Nat) := Depth.budget (Depth.envelope n) d
def treeBound (n d : Nat) := (6*n+12)*(volume n d+1)
def calls (n d : Nat) := treeBound n d * volume n d + 8 * volume n d

def trace {α} : Count α → List E
  | .done xs _ | .fail xs _ => xs
def visits {α} (r : Count α) := (trace r).length
def results : Count E → List E
  | .done _ x => [x]
  | .fail .. => []

/-- A charge per evaluator entry and strict dispatch, plus one charge for the result if successful. -/
def bill (cost : E → Nat) (r : Count E) :=
  ((trace r ++ results r).map cost).sum

def polynomial (n d k : Nat) := (calls n d+1)*(n+treeBound n d+1)^k

theorem bills {cost : E → Nat} {r n d k}
    (size : Sized (treeBound n d) (trace r ++ results r))
    (num : visits r ≤ calls n d)
    (localCost : ∀ x, cost x ≤ (n+nodes x+1)^k) :
    bill cost r ≤ polynomial n d k := by
  have aux : ∀ xs, Sized (treeBound n d) xs →
      (xs.map cost).sum ≤ xs.length*(n+treeBound n d+1)^k := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (cost x)]
      exact Nat.add_le_add (ih fun y hy => h y (.tail _ hy))
        (Nat.le_trans (localCost x) (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.add_le_add_left (h x (.head _)).1 _) _) _))
  apply Nat.le_trans (aux _ size)
  apply Nat.mul_le_mul_right
  rw [List.length_append]
  exact Nat.add_le_add num (by cases r <;> simp [results])

/-- Include the longest UTF-8 token, even when the depth checker
    abstracts its contents to a single scalar or field number. -/
def inputSize (ds : Bindings) (x : E) (e : Expr) := e.size + span ds x
def Aligned (ds : Bindings) (x : E) (e : Expr) :=
  ∃ key pos, Same ⟨e.lower.program,(inputSize ds x e),key,pos⟩ ds x e

theorem growth_bound {ds x b}
    (l : span ds x ≤ b) (m : Linear.Base b) :
    ∀ z ∈ trace (Clock.run ds x) ++ results (Clock.run ds x),
      width z ≤ b+Linear.gain (trace (Clock.run ds x)) := by
  unfold Clock.run
  split
  · rename_i a
    have h := Linear.program (σ:=emptyDefs) (gs:=initial_globals)
      (pr:=fun _ _ => .refl) (ok:=a) m (fun _ => .inr rfl) l
    cases e : Clock.execute emptyDefs ds x initial_globals (fun _ _ => .refl) a <;>
      rw [e] at h
    · simp only [trace,results,List.forall_mem_append,List.forall_mem_singleton]
      exact ⟨h.1,h.2⟩
    · simpa only [trace,results,List.append_nil] using h
  · simp [Count.error,trace,results]

theorem gain_bound {L K xs} (h : Recorded L K xs) :
    Linear.gain xs ≤ (factorLimit K+2)*xs.length := by
  induction xs with
  | nil => simp [Linear.gain]
  | cons z xs ih =>
    have t := ih (fun _ hx => h _ (.tail _ hx))
    have := (h z (.head _)).2
    rw [Linear.gain_cons,List.length_cons,Nat.mul_succ]
    omega

theorem widthRoom (n d : Nat) :
    n+floatLimit+6+(factorLimit (treeBound n d)+2)*calls n d ≤ ceiling (treeBound n d) := by
  let K := treeBound n d
  let V := volume n d
  have big : 12*(V+1) ≤ K := Nat.mul_le_mul_right _ (by omega : 12 ≤ 6*n+12)
  have ge : n ≤ K := Nat.le_trans (by omega : n ≤ 6*n+12)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos V))
  have small := Nat.mul_le_mul_right V (by omega : 8 ≤ K)
  have z := Nat.mul_le_mul_left K (by omega : 2*V ≤ K)
  rw [Nat.mul_left_comm] at z
  have count : 1+calls n d ≤ (K+1)*(K+1) := by
    change 1+(K*V+8*V) ≤ _
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one];omega
  have start : n+floatLimit+6 ≤ factorLimit K+2 := by
    unfold factorLimit;rw [Nat.mul_succ,Nat.add_mul];omega
  have v := Nat.mul_le_mul_left (factorLimit K+2) count
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at v
  exact Nat.le_trans (Nat.add_le_add_right start _) v

theorem finish {L : Layout} {ds x n d} (l : span ds x ≤ n)
    (h : Recorded L (treeBound n d) (trace (Clock.run ds x) ++ results (Clock.run ds x)))
    (num : visits (Clock.run ds x) ≤ calls n d) :
    Sized (treeBound n d) (trace (Clock.run ds x) ++ results (Clock.run ds x)) := by
  intro z hz
  refine ⟨(h z hz).1,?_⟩
  have q := growth_bound (by omega : span ds x ≤ n+floatLimit+6)
    (by unfold Linear.Base;omega) z hz
  have g := gain_bound (L:=L) (K:=treeBound n d) (xs:=trace (Clock.run ds x))
    (fun _ hx => h _ (List.mem_append_left _ hx))
  exact Nat.le_trans q (Nat.le_trans
    (Nat.add_le_add_left (Nat.le_trans g (Nat.mul_le_mul_left _ num)) _) (widthRoom n d))

#print axioms growth_bound
set_option synthInstance.maxSize 512
theorem bound {ds x e d ev} (same : Aligned ds x e)
    (ok : Depth.check e d ev = true) :
    Sized (treeBound (inputSize ds x e) d) (trace (Clock.run ds x) ++ results (Clock.run ds x)) ∧
    visits (Clock.run ds x) ≤ calls (inputSize ds x e) d := by
  obtain ⟨key,pos,same⟩ := same
  let L : Layout := ⟨e.lower.program,(inputSize ds x e),key,pos⟩
  have ver := Depth.extract ok
  unfold Depth.verify Depth.accept at ver
  obtain ⟨hn,hm,hd,ck,v⟩ := of_decide_eq_true ver
  subst d
  have closed : e.uses = [] := by
    simp only [Depth.check,Bool.and_eq_true,List.isEmpty_iff] at ok
    exact ok.1.1.1
  let B := volume (inputSize ds x e) ev.table.d
  have base : allowance ev.table e [] 0 ≤ B := by
    have inc : e.size ≤ inputSize ds x e := Nat.le_add_right _ _
    have grow : Depth.envelope e.size ≤ Depth.envelope (inputSize ds x e) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul inc inc)) _
    apply Nat.le_trans _ (Depth.budget_mono (Nat.le_trans (Depth.lower_bound e) grow) _)
    rw [allowance,Nat.add_zero]
    apply Nat.mul_le_mul hm
    unfold W Duplication.weight
    simp only [List.length_nil,Nat.sub_zero]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  suffices z : Recorded L (treeBound (inputSize ds x e) ev.table.d)
      (trace (Clock.run ds x) ++ results (Clock.run ds x)) ∧
      visits (Clock.run ds x) ≤ calls (inputSize ds x e) ev.table.d from
    ⟨finish (Nat.le_add_left _ _) z.1 z.2,z.2⟩
  unfold Clock.run
  split
  · rename_i a
    have s : Slots L (Val L ev.table) (refs emptyDefs) (ports ev.table none) e.uses 0 := by
      rw [closed];exact .nil
    have pay := enough (L:=L) ck same initial_globals (fun _ _ => .refl) a s v base
    have lim : rate L B*allowance ev.table e [] 0 + 8*allowance ev.table e [] 0
        ≤ calls (inputSize ds x e) ev.table.d := Nat.add_le_add (Nat.mul_le_mul_left _ base) (Nat.mul_le_mul_left 8 base)
    cases he : Clock.execute emptyDefs ds x initial_globals (fun _ _ => .refl) a <;>
      rw [he] at pay <;> simp only [Pay] at pay
    · obtain ⟨sz,n,l,le,_,_,vt⟩ := pay
      exact ⟨whole sz (single (jobFits (.done ⟨_,List.Mem.head [],vt⟩) (Nat.le_trans l base))),
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) le) lim⟩
    · exact ⟨whole pay.1 (by simp [Recorded,results]),Nat.le_trans pay.2 lim⟩
  · exact ⟨by simp [Count.error,Recorded,trace,results],Nat.zero_le _⟩
end Carry
