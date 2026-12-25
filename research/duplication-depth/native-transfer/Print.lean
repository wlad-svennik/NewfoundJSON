import Escapes
namespace Carry
open Bridge Native
set_option maxHeartbeats 1800000

local macro "widths" : tactic => `(tactic|
  (simp (config := {zetaDelta := true}) only [nodes,content,keyWidth,catBytes,padBytes,
    show "".utf8ByteSize = 0 from rfl, show ", ".utf8ByteSize = 2 from rfl,
    show ": ".utf8ByteSize = 2 from rfl, show " ".utf8ByteSize = 1 from rfl,
    show "(".utf8ByteSize = 1 from rfl, show ")".utf8ByteSize = 1 from rfl,
    show "-".utf8ByteSize = 1 from rfl, show "-(".utf8ByteSize = 2 from rfl,
    show "{".utf8ByteSize = 1 from rfl, show "}".utf8ByteSize = 1 from rfl,
    show "[".utf8ByteSize = 1 from rfl, show "]".utf8ByteSize = 1 from rfl,
    show "<".utf8ByteSize = 1 from rfl, show "> ".utf8ByteSize = 2 from rfl,
    show "> [".utf8ByteSize = 3 from rfl, show ",".utf8ByteSize = 1 from rfl,
    show "[]".utf8ByteSize = 2 from rfl, show "{}".utf8ByteSize = 2 from rfl,
    Bool.false_eq_true,if_false,if_true,Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    <;> omega))

theorem printAux (e : E) (pretty : Bool) (d : Nat) (tail : Bool) (buf : String) (close : Bool)
    (R : Nat) (h : d + nodes e ≤ R) :
    (render e pretty d tail buf close).utf8ByteSize ≤
      buf.utf8ByteSize + (48+4*R)*nodes e + 36*content e := by
  induction e,pretty,d,tail,buf,close using Native.render.induct with
  | case1 | case2 | case3 | case4 => rw [render];widths
  | case5 _ _ _ _ _ v => have := quoteBytes v;rw [render];widths
  | case6 _ _ _ _ _ _ _ ne => rw [render.eq_6 _ _ _ _ _ _ _ ne];widths
  | case7 => rw [render,if_pos rfl];widths
  | case8 _ _ _ _ _ ne => rw [render,if_neg ne];widths
  | case9 _ _ _ _ _ p _ ih =>
    have := patternPrint p false
    rw [nodes] at h
    specialize ih (by omega)
    rw [render];widths
  | case10 => rw [render];widths
  | case11 pretty _ _ _ _ _ ne ih =>
    rw [nodes] at h
    specialize ih (by omega)
    rw [render.eq_10 _ _ _ _ _ _ ne]
    cases pretty <;> widths
  | case12 _ _ _ _ _ _ p _ s ih ik =>
    have := patternPrint p false
    simp only [nodes] at h
    specialize ih (by omega)
    specialize ik (by omega)
    rw [render];widths
  | case13 pretty d tail buf close k x lv u v w ht ne ih =>
    simp only [nodes] at h
    specialize ih (by dsimp only [lv];split <;> omega)
    cases k with
    | none => rw [render.eq_12 _ _ _ _ _ _ ne,if_pos ht];cases pretty <;> cases tail <;> widths
    | some z => rw [render.eq_13,if_pos ht];have := quoteBytes z;cases pretty <;> cases tail <;> widths
  | case14 pretty d tail buf close k x lv u v w ht ne ih =>
    simp only [nodes] at h
    specialize ih (by dsimp only [lv];split <;> omega)
    cases k with
    | none => rw [render.eq_12 _ _ _ _ _ _ ne,if_neg ht];cases pretty <;> cases tail <;> widths
    | some z => rw [render.eq_13,if_neg ht];have := quoteBytes z;cases pretty <;> cases tail <;> widths
  | case15 pretty d tail buf close k x xs ne lv u v w q nn ih ik =>
    simp only [nodes] at h
    specialize ih (by dsimp only [lv];split <;> omega)
    specialize ik (by dsimp only [lv];split <;> omega)
    cases k with
    | none => rw [render.eq_14 _ _ _ _ _ _ _ nn ne];cases pretty <;> cases tail <;> widths
    | some z => rw [render.eq_15 _ _ _ _ _ _ _ _ nn];have := quoteBytes z;cases pretty <;> cases tail <;> widths
  | case16 _ _ _ _ _ _ val op ih | case17 _ _ _ _ _ _ val op ih =>
    simp only [nodes] at h
    specialize ih (by omega)
    rw [@render.eq_def _ _ _ _ _ _]
    simp (config := {zetaDelta := true}) only [op,if_true,if_false]
    widths
  | case18 _ _ _ _ _ _ _ _ ne op l ih ik | case19 _ _ _ _ _ _ _ _ ne op l ih ik =>
    simp only [nodes] at h
    specialize ih (by omega)
    specialize ik (by omega)
    rw [render.eq_18 _ _ _ _ _ _ _ _ ne]
    simp (config := {zetaDelta := true}) only [op,if_true,if_false]
    widths
  | case20 _ _ _ _ _ _ _ ih =>
    simp only [nodes] at h
    specialize ih (by omega)
    rw [render.eq_19];widths
  | case21 _ _ _ _ _ _ _ ne nx np s ih ik =>
    simp only [nodes] at h
    specialize ih (by omega)
    specialize ik (by omega)
    rw [render.eq_20 _ _ _ _ _ _ _ ne nx np];widths

def printBound (D : Nat) := (48+4*D)*D

theorem print_size {e D} (pretty : Bool) (h : bytes e ≤ D) :
    (render e pretty).utf8ByteSize ≤ printBound D := by
  unfold bytes at h
  have w := printAux e pretty 0 false "" false D (by omega)
  have g := Nat.mul_le_mul_left (48+4*D) h
  unfold printBound
  simp only [show "".utf8ByteSize = 0 from rfl,Nat.mul_add,Nat.add_mul] at *
  omega

theorem printed_transfer {keys src e d ev v}
    (accept : runChecked keys src e d ev = some (.ok v)) (pretty : Bool) :
    Native.process src false pretty = .ok (render v (pretty && pureJSON v)) ∧
    ∀ layout, (render v layout).utf8ByteSize ≤
      printBound (byteBound (allowanceFor src.utf8ByteSize) d) := by
  obtain ⟨eq,he,_,_,_,_,_,_,m⟩ := checked_transfer accept
  constructor
  · unfold Native.process
    rw [eq]
    rfl
  intro layout
  apply print_size
  have z := m.2.1
  cases h : countedText src <;> rw [h] at he z
  · cases he;exact z _ (List.mem_append_right _ (.head _))
  · contradiction

#print axioms printed_transfer
end Carry
