import BufferWork
namespace Carry.Work
open Bridge Native
local infixl:65 " +++ " => join

/-- The renderer with a persistent output buffer. All recursive calls use
    exactly the same layouts and delimiters as Native.render. -/
def build (e : E) (pretty : Bool) (d : Nat) (tail : Bool)
    (buf : Buffer) (closeArray : Bool := false) : Buffer :=
  match e with
  | .v x | .g x | .fn x | .ref x _ => buf +++ leaf x
  | .lit "str" v => buf +++ escaped v
  | .lit _ v => buf +++ leaf v
  | .nil => if tail then buf +++ leaf "" else buf +++ leaf "[]"
  | .lam p b => (build b false 0 false (buf +++ leaf "{" +++ pat p false +++ leaf ": ")) +++ leaf "}"
  | .obj .nil => buf +++ leaf "{}"
  | .obj fs =>
    let s := build fs pretty (d+1) true (buf +++ leaf "{")
    s +++ (if pretty then padding d else leaf "") +++ leaf "}"
  | .cell none (.obj fs) (.lam p b) =>
    let s := build fs false 0 true (buf +++ leaf "{")
    (build b false 0 false (s +++ leaf ", " +++ pat p false +++ leaf ": ")) +++ leaf "}"
  | .cell k x xs =>
    let level := if tail then d else d+1
    let s := if tail then buf else buf +++ leaf "["
    let s := if pretty then s +++ padding level else s
    let s := match k with | none => s | some key => s +++ escaped key +++ leaf ": "
    let s := build x pretty level false s
    match xs with
    | .nil =>
      if tail && !closeArray then s
      else s +++ (if pretty then padding (level-1) else leaf "") +++ leaf "]"
    | _ => build xs pretty level true (s +++ leaf (if pretty then "," else ", ")) (!tail || closeArray)
  | .ap (.fn "neg") a =>
    let v := build a false 0 false (leaf "")
    if v.str.startsWith "-" || (match a with | .ap .. => true | _ => false)
    then buf +++ leaf "-(" +++ v +++ leaf ")" else buf +++ leaf "-" +++ v
  | .ap (.fn op) (.cell none x (.cell none y .nil)) =>
    if ["+","-","*","/","==","!="].contains op then
      let l := build x false 0 false (buf +++ leaf "(")
      (build y false 0 false (l +++ leaf " " +++ leaf op +++ leaf " ")) +++ leaf ")"
    else
      let l := build x false 0 false (buf +++ leaf "<" +++ leaf op +++ leaf "> [")
      (build y false 0 false (l +++ leaf ", ")) +++ leaf "]"
  | .ap (.lam (.lo "") _) (.obj (.cell (some "") x .nil)) =>
    (build x false 0 false (buf +++ leaf "{")) +++ leaf "}"
  | .ap f a =>
    let s := build f false 0 false (buf +++ leaf "<")
    build a false 0 false (s +++ leaf "> ")

theorem join_str (x y) : (join x y).str = x.str++y.str := rfl
theorem join_ops (x y) : (join x y).ops = x.ops+y.ops+1 := rfl
theorem leaf_str (x) : (leaf x).str = x := rfl
theorem leaf_ops (x) : (leaf x).ops = 1 := rfl


local macro "finishBuf" : tactic => `(tactic|
  (simp (config := {zetaDelta := true}) only [nodes,content,keyWidth,join_ops,join_str,
    leaf_ops,leaf_str,(escaped_ok _).1,(pat_ok _ _).1,padding,String.append_empty,
    if_true,if_false,Bool.false_eq_true,Nat.mul_add,Nat.mul_one] at *
   <;> first | omega | constructor
   all_goals first | omega | simp_all (config := {zetaDelta := true}) only [join_str,leaf_str,(escaped_ok _).1,(pat_ok _ _).1]
   all_goals split <;> first | contradiction | rfl
   ))

set_option maxHeartbeats 3000000 in
theorem build_ok (e : E) (pretty : Bool) (d : Nat) (tail : Bool) (buf : Buffer) (close : Bool)
    (R : Nat) (h : d + nodes e ≤ R) :
    (build e pretty d tail buf close).str = render e pretty d tail buf.str close ∧
    (build e pretty d tail buf close).ops ≤ buf.ops+(100+10*R)*nodes e+4*content e := by
  induction e,pretty,d,tail,buf,close using build.induct with
  | case1 | case2 | case3 | case4 => rw [build,render];finishBuf
  | case5 _ _ _ _ _ v => have := (escaped_ok v).2;rw [build,render];finishBuf
  | case6 _ _ _ _ _ _ _ ne => rw [build.eq_6 _ _ _ _ _ _ _ ne,render.eq_6 _ _ _ _ _ _ _ ne];finishBuf
  | case7 => rw [build,render,if_pos rfl];finishBuf
  | case8 _ _ _ _ _ ne => rw [build,render,if_neg ne,if_neg ne];finishBuf
  | case9 _ _ _ _ _ p _ ih =>
    have := (pat_ok p false).2
    rw [nodes] at h
    obtain ⟨rh,th⟩ := ih (by omega)
    rw [build,render];finishBuf
  | case10 => rw [build,render];finishBuf
  | case11 pretty _ _ _ _ _ ne ih =>
    rw [nodes] at h
    obtain ⟨rh,th⟩ := ih (by omega)
    rw [build.eq_10 _ _ _ _ _ _ ne,render.eq_10 _ _ _ _ _ _ ne]
    cases pretty <;> finishBuf
  | case12 _ _ _ _ _ _ p _ s ih ik =>
    have := (pat_ok p false).2
    simp only [nodes] at h
    obtain ⟨rh,th⟩ := ih (by omega)
    obtain ⟨rk,tk⟩ := ik (by omega)
    rw [build,render];finishBuf
  | case13 pretty d tail buf close k x lv u v w ht ne ih =>
    simp only [nodes] at h
    obtain ⟨rh,th⟩ := ih (by dsimp only [lv];split <;> omega)
    cases k with
    | none => rw [build.eq_12 _ _ _ _ _ _ ne,render.eq_12 _ _ _ _ _ _ ne,if_pos ht,if_pos ht];cases pretty <;> cases tail <;> finishBuf
    | some z => rw [build.eq_13,render.eq_13,if_pos ht,if_pos ht];have := (escaped_ok z).2;cases pretty <;> cases tail <;> finishBuf
  | case14 pretty d tail buf close k x lv u v w ht ne ih =>
    simp only [nodes] at h
    obtain ⟨rh,th⟩ := ih (by dsimp only [lv];split <;> omega)
    cases k with
    | none => rw [build.eq_12 _ _ _ _ _ _ ne,render.eq_12 _ _ _ _ _ _ ne,if_neg ht,if_neg ht];cases pretty <;> cases tail <;> finishBuf
    | some z => rw [build.eq_13,render.eq_13,if_neg ht,if_neg ht];have := (escaped_ok z).2;cases pretty <;> cases tail <;> finishBuf
  | case15 pretty d tail buf close k x xs ne lv u v w q nn ih ik =>
    simp only [nodes] at h
    obtain ⟨rh,th⟩ := ih (by dsimp only [lv];split <;> omega)
    obtain ⟨rk,tk⟩ := ik (by dsimp only [lv];split <;> omega)
    cases k with
    | none => rw [build.eq_14 _ _ _ _ _ _ _ nn ne,render.eq_14 _ _ _ _ _ _ _ nn ne];cases pretty <;> cases tail <;> finishBuf
    | some z => rw [build.eq_15 _ _ _ _ _ _ _ _ nn,render.eq_15 _ _ _ _ _ _ _ _ nn];have := (escaped_ok z).2;cases pretty <;> cases tail <;> finishBuf
  | case16 _ _ _ _ _ a val op ih | case17 _ _ _ _ _ a val op ih =>
    simp only [nodes] at h
    obtain ⟨rh,th⟩ := ih (by omega)
    rw [@build.eq_def _ _ _ _ _ _,@render.eq_def _ _ _ _ _ _]
    cases a <;> simp (config := {zetaDelta := true}) only [rh,leaf_str] at op ⊢ <;>
      simp only [op,if_true,if_false] <;> finishBuf
  | case18 _ _ _ _ _ _ _ _ ne op l ih ik | case19 _ _ _ _ _ _ _ _ ne op l ih ik =>
    simp only [nodes] at h
    obtain ⟨rh,th⟩ := ih (by omega)
    obtain ⟨rk,tk⟩ := ik (by omega)
    rw [build.eq_18 _ _ _ _ _ _ _ _ ne,render.eq_18 _ _ _ _ _ _ _ _ ne]
    simp (config := {zetaDelta := true}) only [op,if_true,if_false]
    finishBuf
  | case20 _ _ _ _ _ _ _ ih =>
    simp only [nodes] at h
    obtain ⟨rh,th⟩ := ih (by omega)
    rw [build.eq_19,render.eq_19];finishBuf
  | case21 _ _ _ _ _ _ _ ne nx np s ih ik =>
    simp only [nodes] at h
    obtain ⟨rh,th⟩ := ih (by omega)
    obtain ⟨rk,tk⟩ := ik (by omega)
    rw [build.eq_20 _ _ _ _ _ _ _ ne nx np,render.eq_20 _ _ _ _ _ _ _ ne nx np];finishBuf


#print axioms build_ok
end Carry.Work
