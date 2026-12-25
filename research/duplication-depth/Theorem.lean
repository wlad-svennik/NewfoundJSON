import Steps
set_option synthInstance.maxSize 512
namespace Depth

/-- Number of concrete nodes plus bit payload, with no latent code reserve. -/
def E.raw : E → Nat
  | .hole _ | .nil => 1
  | .pair _ a r | .app _ _ _ a r | .arith _ _ _ a r | .invoke _ _ a r | .screen _ a r =>
      1 + a.raw + r.raw
  | .node _ b xs => 1+b+xs.raw

def Pat.raw : Pat → Nat
  | .bind xs => 1 + xs.length
  | .tuple _ p => 1 + p.raw
  | .endp => 1
  | .next _ p ps => 1+p.raw+ps.raw

structure Source where
  expr : E
  code : List (Nat × Code)
  deriving Repr

def Source.program (s : Source) : Program := fun i =>
  (s.code.lookup i).getD ⟨.endp, .nil, 0⟩

def Source.size (s : Source) := s.expr.raw +
  (s.code.map (fun p => p.2.body.raw + p.2.pat.raw)).sum + 2

/-- The Boolean proof checker. The root port is supplied as part of the
    witness. The width parameter cannot be inflated by the witness. -/
def accept (s : Source) (d : Nat) (c : C) (root : Port) : Bool :=
  decide (c.n ≤ s.size ∧ s.expr.units ≤ s.size ∧ c.d = d ∧
     Checks s.program c ∧ Has c (s.expr.label []) root)

def E.depth : E → Nat
  | .hole _ | .nil => 0
  | .node t _ fs => max t.h.length fs.depth
  | .pair _ a b | .app _ _ _ a b | .screen _ a b | .invoke _ _ a b | .arith _ _ _ a b =>
      max a.depth b.depth

variable {P : Program} {c : C} {u v : E} {p : Target}

theorem depths (h : Good c u p) : u.depth ≤ c.d := by
  induction u generalizing p <;> cases p <;>
    simp only [Good,valid,E.depth,Bool.and_eq_true,decide_eq_true_eq,Nat.max_le] at * <;>
    try contradiction
  all_goals try exact Nat.zero_le _
  case node.one ih _ => exact ⟨h.1.2.1, ih h.2⟩
  all_goals first | exact ⟨by apply_assumption; exact h.1.2, by apply_assumption; exact h.2⟩
                  | skip

/-- Charging one per node covers pairs and empty tails up to a constant. -/
def allowance : Target → Nat
  | .one _ => 0
  | .row _ => 1

theorem raw_le (h : Good c u p) : u.raw + 1 ≤ 4*u.units + 2*allowance p := by
  induction u generalizing p with
  | nil | hole => cases p <;> simp [Good,valid,E.raw,E.units,allowance] at *
  | pair _ _ _ ia ib =>
    cases p with
    | one => simp [Good,valid] at h
    | row =>
      have ha := ia (pair_ok.mp h).1.2
      have hb := ib (pair_ok.mp h).2
      simp only [E.raw,E.units,allowance] at ha hb ⊢
      omega
  | node _ _ _ ih =>
    cases p with
    | row => simp [Good,valid] at h
    | one =>
      have hb := ih (node_ok.mp h).2
      simp only [E.raw,E.units,allowance] at hb ⊢
      omega
  | app _ _ _ _ _ ia ib | screen _ _ _ ia ib | invoke _ _ _ _ ia ib | arith _ _ _ _ _ ia ib =>
    cases p with
    | row => simp [Good,valid] at h
    | one =>
      simp only [Good,valid,Bool.and_eq_true] at h
      have ha := ia h.1.2
      have hb := ib h.2
      simp only [E.raw,E.units,allowance] at ha hb ⊢
      omega

/-- Includes every finite prefix, even a prefix ending in an error. -/
inductive Run (P : Program) : E → Nat → E → Prop where
  | start (t) : Run P t 0 t
  | next : Run P t m a → Step P a b → Run P t (m+1) b

theorem Run.bound {m} (ck : Checks P c) (run : Run P u m v)
    (g : Good c u p) : Good c v p ∧ μ c v + m ≤ μ c u := by
  induction run with
  | start => exact ⟨g,by simp⟩
  | next _ st ih =>
    obtain ⟨gv,lt⟩ := st.preserve ck ih.1
    exact ⟨gv,by have := ih.2; omega⟩

def budget (n d : Nat) := n * ((n+1)*(2*n+1)^d)

theorem initial {s : Source} (hn : c.n ≤ s.size) (hm : s.expr.units ≤ s.size) :
    μ c (s.expr.label []) ≤ budget s.size c.d := by
  apply Nat.le_trans (label_le c [] s.expr)
  apply Nat.mul_le_mul hm
  unfold W Duplication.weight
  simp only [List.length_nil,Nat.sub_zero]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem accessible {u : E} (ck : Checks P c) (g : Good c u p) :
    Acc (fun y x => Step P x y) u := by
  apply Acc.intro
  intro y h
  exact accessible ck (h.preserve ck g).1
termination_by μ c u
decreasing_by exact (h.preserve ck g).2

/-- Soundness from the executable decision alone. No assumed run to
    completion, map bound, copy trace, flow invariant or termination oracle. -/
theorem sound {s : Source} {d root} (ok : accept s d c root = true) :
    Acc (fun y x => Step s.program x y) (s.expr.label []) ∧
    ∀ m v, Run s.program (s.expr.label []) m v →
      Has c v root ∧ v.depth ≤ d ∧ v.units + m ≤ budget s.size d ∧
      v.raw + 4*m ≤ 4*budget s.size d := by
  unfold accept at ok
  obtain ⟨hn,hm,rfl,ck,g⟩ := of_decide_eq_true ok
  refine ⟨accessible ck g, fun m v run => ?_⟩
  obtain ⟨gv,mv⟩ := run.bound ck g
  have h := Nat.le_trans mv (initial hn hm)
  have := units_le c v
  have r := raw_le gv
  simp only [allowance] at r
  exact ⟨gv,depths gv,by omega,by omega⟩

#print axioms sound
end Depth
