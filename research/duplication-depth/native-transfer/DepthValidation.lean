import DepthAgreement
namespace Carry.Minimum
open Gen Depth
variable {m b d : Nat}

def tune (c : C) (b : Nat) : C := {c with d := b}

theorem pat_same (c : C) (b : Nat) (f : T) (p : Pat) (q : Target) :
    patOK (tune c b) f p q = patOK c f p q := by
  induction p generalizing q <;> cases q <;> simp only [patOK, *] <;> rfl

/-- All tests on the history of a labelled body succeed at either bound.
    Unlabelled data in the ports is unchanged. -/
theorem body_same (c : C) (g : Env) (e : E) (q : Target) {h : H}
    (l : h.length ≤ b) (k : h.length ≤ c.d) :
    valid (tune c b) g (e.label h) q = valid c g (e.label h) q := by
  induction e generalizing q <;> cases q <;>
    simp only [E.label,valid, *,Depth.fits,numbers,T.atH_len,show (tune c b).d = b from rfl,
      true_and] <;> rfl

theorem audit_same (P : Program) (c : C) (f a : T)
    (l : f.h.length ≤ b) (k : f.h.length ≤ c.d) :
    audit P (tune c b) f a = audit P c f a := by
  unfold audit
  cases f.k <;> try rfl
  simp only [LamOK,pat_same,body_same _ _ _ _ l k]
  rfl

def CopyFits (b : Nat) (cs : List (T × Int)) :=
  ∀ z ∈ cs, z.1.h.length < b

theorem accept_same (e : Source) (c : C) (root : Port)
    (le : b ≤ c.d) (copies : CopyFits b c.copies)
    (calls : ∀ p ∈ c.calls, p.1.h.length ≤ b) :
    accept e b (tune c b) root = accept e c.d c root := by
  have eq : copiesOK (tune c b) ↔ copiesOK c := by
    exact ⟨fun h z hz => ⟨Nat.lt_of_lt_of_le (copies z hz) le,(h z hz).2⟩,
      fun h z hz => ⟨copies z hz,(h z hz).2⟩⟩
  have ck : Checks e.program (tune c b) ↔ Checks e.program c := by
    unfold Checks
    rw [eq]
    apply and_congr_right;intro _
    apply and_congr_right;intro _
    apply forall_congr';intro p
    apply forall_congr';intro hp
    rw [audit_same _ _ _ _ (calls p hp) (Nat.le_trans (calls p hp) le)]
  apply Bool.eq_iff_iff.mpr
  simp only [accept,decide_eq_true_eq,ck,Has,Good,show (tune c b).d = b from rfl,
    body_same (h:=[]) c none e.expr (.one root) (Nat.zero_le b) (Nat.zero_le c.d)]
  rfl

theorem table_same (s : DB) (n k : Nat) (e : Source) (le : b ≤ d)
    (v : Valid m b s) (copies : CopyFits b (pack s n d k).copies) :
    verify e b (pack s n b k) = verify e d (pack s n d k) := by
  apply accept_same e (pack s n d k).table (pack s n d k).root le copies
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  obtain ⟨r,hr,rfl⟩ := from_ids hz
  exact lens (tags (v.all _ hr)).1

theorem validate_same (src : String) (x : Bridge.E) (le : b ≤ d)
    (eq : dataBase b x = dataBase d x)
    (copies : CopyFits b (proposeTree src d x).1.evidence.copies) :
    Front.validate (proposeTree src b x).1 = Front.validate (proposeTree src d x).1 := by
  let e := tree x
  have v := (stable b x).2.2.1
  rw [eq] at v
  have ev := table_same (dataBase d x) e.lower.size (nodes x) e.lower le v copies
  have checkEq : check e b (pack (dataBase b x) e.lower.size b (nodes x)) =
      check e d (pack (dataBase d x) e.lower.size d (nodes x)) := by
    rw [eq]
    simp only [check,Fast.verify_eq,ev]
  have req (i : Nat) : (proposeTree src i x).1 =
      ⟨src,keys x,e,i,pack (dataBase i x) e.lower.size i (nodes x)⟩ := rfl
  simp only [req,Front.validate,approved,checkEq]
  rfl

#print axioms validate_same
end Carry.Minimum
