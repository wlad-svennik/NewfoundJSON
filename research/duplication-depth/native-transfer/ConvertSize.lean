import PackSize

namespace Carry.Gen
open Bridge (P E Bindings)
open Depth (Expr Pattern)
open Front (numberSpace payload namesSpace)

theorem keys_size (x : E) :
    (keys x).length ≤ nodes x ∧ ((keys x).map fun k => 1+k.utf8ByteSize).sum ≤ bytes x := by
  induction x <;> simp only [keys,bytes,nodes,content,List.length_append,List.map_append,
    Duplication.sum_append,List.length_nil,List.map_nil,List.sum_nil] at * <;> try omega
  case cell k a b ia ib =>
    cases k <;> simp [keyWidth] <;> omega

theorem wrap_size (ds x) : bytes (wrap ds x) ≤ 3*parsedSize ds x := by
  induction ds with
  | nil => simp [wrap,parsedSize];omega
  | cons a ds ih =>
    rcases a with ⟨z,y⟩
    simp only [wrap,bytes,parsedSize,nodes,content,pins,pBytes] at *
    omega

def weight (e : Expr) := e.size+payload e
def pweight (p : Pattern) := p.size+namesSpace p
def price (m : Nat) := 20+8*m

theorem arity_le (p : P) : arity p ≤ pins p := by
  induction p <;> simp only [arity,pins] <;> omega
theorem width_le (x : E) : widthOf x ≤ nodes x := by
  induction x <;> simp only [widthOf,nodes] <;> omega

theorem pattern_le {m} (p : P) (r : Bool) (j : Nat) (h : j+pins p ≤ m) :
    pweight (pattern p r j) ≤ price m*pins p+8*pBytes p := by
  induction p generalizing j r with
  | cons p q ia ib =>
    rw [pins] at h
    have a := ia false 0 (by omega)
    have b := ib true (j+1) (by omega)
    have z := arity_le q
    have l := num_le (by omega : 1+arity q ≤ m)
    have u := num_le (by omega : j ≤ m)
    cases r <;> simp only [pweight,pattern,Bool.false_eq_true,if_false,if_true,Pattern.size,
      namesSpace,pins,pBytes,Nat.mul_add,Nat.mul_one,price] at * <;> omega
  | nil =>
    cases r <;> simp [pweight,pattern,Pattern.size,namesSpace,price,pins,pBytes,numberSpace] <;> omega
  | _ => simp [pweight,pattern,Pattern.size,namesSpace,price,pins,pBytes];omega

theorem numberSpace_zero : numberSpace 0 = 1 := by simp [numberSpace]

theorem fb_le (a b) : weight (fallback a b) ≤ weight a + weight b + 4 := by
  induction a <;> simp only [fallback,weight,Expr.size,payload,numberSpace_zero] at * <;> omega

theorem frame_le {i k w m} (a : i ≤ m) (b : k ≤ m) (c : w ≤ m) (row x y) :
    weight (frame i k w row x y) ≤ price m + weight x + weight y := by
  have f := num_le a
  have g := num_le b
  have h := num_le c
  unfold frame
  split
  · simp only [weight,Expr.size,payload,price];omega
  split
  · rename_i _ fs j p z
    have t := fb_le fs (.lam j p z)
    simp only [weight,Expr.size,payload,price] at *;omega
  · simp only [weight,Expr.size,payload,price];omega


theorem app_le {light : Bool} {i m} (a : i ≤ m) (op x y) :
    weight (applyOp light i op x y) ≤ price m + weight x + weight y := by
  have f := num_le a
  have z := num_le (by omega : i+1 ≤ m+1)
  unfold applyOp
  repeat' first | split | (simp only [weight,Expr.size,payload,price,numberSpace_zero] at *;omega)

theorem convert_le {mode : Arithmetic} {m} {ks : List String} (k : ks.length+1 ≤ m) (x : E)
    (i r j) (l : i+nodes x ≤ m) (b : j+nodes x ≤ m) :
    weight (translate mode ks x i r j) ≤ price m*nodes x+8*content x := by
  induction x generalizing mode i r j with
  | ap x y ia ib =>
    rw [nodes] at l b
    have a := ia (mode:=(mode.function x y)) (i+1) false 0 (by omega) (by omega)
    have c := ib (mode:=mode) (i+1+nodes x) false 0 (by omega) (by omega)
    rw [translate]
    apply Nat.le_trans (app_le (light:=mode.fresh (opName x) y) (by omega : i ≤ m) _ _ _)
    simp only [nodes,content,Nat.mul_add,Nat.mul_one];omega
  | cell key x y ia ib =>
    rw [nodes] at l b
    have a := ia (mode:=mode) (i+1) false 0 (by omega) (by omega)
    have c := ib (mode:=mode) (i+1+nodes x) true (j+1) (by omega) (by omega)
    have w := width_le y
    have q : (match key with | some z => ks.idxOf z+1 | none => j) ≤ m := by
      cases key with
      | none => dsimp only;omega
      | some z =>
        have le : ks.idxOf z ≤ ks.length := by
          by_cases h : z ∈ ks
          · exact Nat.le_of_lt (List.idxOf_lt_length h)
          · exact Nat.le_of_eq (List.idxOf_eq_length h)
        exact Nat.le_trans (Nat.succ_le_succ le) k
    rw [translate.eq_def]
    dsimp only
    apply Nat.le_trans (frame_le (by omega : i ≤ m) q (by omega : 1+widthOf y ≤ m) _ _ _)
    simp only [nodes,content,Nat.mul_add,Nat.mul_one];omega
  | lam p y ih =>
    rw [nodes] at l
    have a := ih (mode:=(mode.enter p)) (i+1) false 0 (by omega) (by omega)
    have c := pattern_le p false 0 (by omega : 0+pins p ≤ m)
    have t := num_le (by omega : i ≤ m)
    simp only [translate,weight,pweight,Expr.size,payload,nodes,content,Nat.mul_add,Nat.mul_one,price] at *
    omega
  | obj y ih =>
    rw [nodes] at l
    have a := ih (mode:=mode) (i+1) true 0 (by omega) (by omega)
    have t := num_le (by omega : i ≤ m)
    simp only [translate,weight,Expr.size,payload,nodes,content,Nat.mul_add,Nat.mul_one,price] at *
    omega
  | lit t z =>
    have a := num_le (by omega : i ≤ m)
    rw [translate]
    split
    · have h := num_le (show 4*z.utf8ByteSize ≤ 4*z.utf8ByteSize from Nat.le_refl _)
      simp only [weight,Expr.size,payload,nodes,content,price,Nat.mul_one]
      omega
    · simp only [weight,Expr.size,payload,nodes,content,price,Nat.mul_one,numberSpace_zero];omega
  | _ =>
    have a := num_le (by omega : i ≤ m)
    cases r <;> simp [weight,translate,Expr.size,nodes,content,payload,price,numberSpace_zero,Nat.mul_add] <;> omega

theorem shape_pattern (p : P) (r : Bool) (j) :
    (pattern p r j).size ≤ 2*pins p := by
  induction p generalizing r j with
  | cons p q ip iq =>
    have a := ip false 0
    have b := iq true (j+1)
    cases r <;> simp [pattern,Pattern.size,pins] <;> omega
  | _ => cases r <;> simp [pattern,Pattern.size,pins]

theorem fb_size (a b : Expr) :
    (fallback a b).size ≤ 2+a.size+b.size := by
  induction a <;> simp only [fallback,Expr.size] at * <;> omega

theorem frame_size (i k w row a b) :
    (frame i k w row a b).size ≤ 4+a.size+b.size := by
  unfold frame
  split
  · simp [Expr.size]
  split
  · rename_i _ fs j p z
    have t := fb_size fs (.lam j p z)
    simp only [Expr.size] at *;omega
  · simp only [Expr.size];omega

theorem app_size {light : Bool} (i op a b) :
    (applyOp light i op a b).size ≤ 4+a.size+b.size := by
  unfold applyOp
  repeat' first | split | (simp only [Expr.size];omega)

theorem convert_size {mode : Arithmetic} (x : E) (ks i r j) :
    (translate mode ks x i r j).size ≤ 4*bytes x := by
  induction x generalizing mode i r j with
  | ap a b ia ib =>
    rw [translate]
    apply Nat.le_trans (app_size (light:=mode.fresh (opName a) b) _ _ _ _)
    have x := ia (mode:=(mode.function a b)) (i+1) false 0
    have y := ib (mode:=mode) (i+1+nodes a) false 0
    simp only [bytes,nodes,content] at *;omega
  | cell k a b ia ib =>
    rw [translate.eq_def]
    dsimp only
    apply Nat.le_trans (frame_size _ _ _ _ _ _)
    have x := ia (mode:=mode) (i+1) false 0
    have y := ib (mode:=mode) (i+1+nodes a) true (j+1)
    simp only [bytes,nodes,content] at *;omega
  | lam p b ih =>
    have x := ih (mode:=(mode.enter p)) (i+1) false 0
    have y := shape_pattern p false 0
    simp only [translate,Expr.size,bytes,nodes,content] at *;omega
  | obj b ih =>
    have x := ih (mode:=mode) (i+1) true 0
    simp only [translate,Expr.size,bytes,nodes,content] at *;omega
  | lit k s => rw [translate];split <;> simp only [Expr.size,bytes,nodes,content] <;> omega
  | _ => cases r <;> simp [translate,Expr.size,bytes,nodes,content] <;> omega

theorem span_le (e : Expr) : Depth.Fast.span e ≤ e.size := by
  induction e <;> simp only [Depth.Fast.span,Expr.size] <;> omega

def tree (x : E) := convert (keys x) x 1 false 0
def annotation (m : Nat) := price m*m+8*m

theorem converted (x : E) :
    let m := domain (bytes x)
    (tree x).size ≤ m ∧ weight (tree x) ≤ annotation m ∧ nodes x+1 ≤ m := by
  have a := convert_size (mode:=arithmetic x) x (keys x) 1 false 0
  have k := (keys_size x).1
  have nx : 1+nodes x ≤ domain (bytes x) := by unfold domain bytes;omega
  have u := convert_le (mode:=arithmetic x) (Nat.le_trans (Nat.succ_le_succ k) (by omega : nodes x+1 ≤ domain (bytes x)))
    x 1 false 0 nx (by omega)
  refine ⟨by unfold tree convert domain;omega,Nat.le_trans u ?_,by omega⟩
  unfold annotation
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
    (Nat.mul_le_mul_left _ (by unfold domain bytes;omega))
#print axioms converted
end Carry.Gen
