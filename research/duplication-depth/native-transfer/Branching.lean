import Padding
set_option synthInstance.maxSize 512
namespace Depth.Fast.Branching

def nest : Nat → Pattern
  | 0 => .name "x"
  | n+1 => .tuple 1 (.next 0 (nest n) .endp)

def term (n : Nat) := Expr.lam 1 (nest n) (.atom 2 0)
def f : T := ⟨.lam,1,[],1⟩
def arr : T := ⟨.arr,3,[],1⟩
def cert : Evidence :=
  {padded 0 with n := 1, root := [f], res := [((2,[]),[sc 0])], answers := [((f,arr),[sc 0])], kids := [((arr,0),[arr,arr])]}

/-- Number of leaf tests in the original recursive expansion on a
    successful pattern. All alternatives are visited on success. -/
def leaves (c : C) : Pat → Target → Nat
  | .bind _,.one p => p.length
  | .tuple w ps,.one p => (p.map fun a =>
      if a.k = .arr ∧ a.w = w then leaves c ps (.row a) else 0).sum
  | .next i p ps,.row a => leaves c p (.one (c.kid a i))+leaves c ps (.row a)
  | _,_ => 0

theorem double (p : Pat) :
    patOK cert.table f p (.one [arr,arr]) = patOK cert.table f p (.one [arr]) ∧
    leaves cert.table p (.one [arr,arr]) = leaves cert.table p (.one [arr]) * 2 := by
  cases p <;> simp [patOK,leaves,Nat.mul_two]

theorem fork (n : Nat) :
    patOK cert.table f ((nest n).bind []) (.one [arr]) = true ∧
    leaves cert.table ((nest n).bind []) (.one [arr]) = 2^n ∧
    (nest n).names = ["x"] ∧ (nest n).size = 1+3*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : cert.table.kid arr 0 = [arr,arr] := by decide
    have w : arr.k = K.arr ∧ arr.w = 1 := by decide
    simp only [nest,Pattern.bind,Pattern.names,Pattern.size,patOK,leaves,List.all_cons,
      List.all_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      if_pos w,h,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,Nat.pow_succ]
    rw [(double _).1,(double _).2,ih.1,ih.2.1];simp;omega

theorem accepted (n : Nat) : check (term n) 0 cert = true := by
  have name := (fork n).2.2.1
  have shut : (term n).uses = [] := rfl
  have pos : (term n).positions.Nodup := by change [1,2].Nodup;decide
  have wf : (term n).wf = true := by simp [term,Expr.wf,name]
  unfold check
  rw [shut,wf,decide_eq_true pos,verify_eq]
  change Depth.verify (term n).lower 0 cert = true
  unfold Depth.verify accept
  apply decide_eq_true
  have l : 1 ≤ (term n).lower.size := by unfold Source.size;omega
  refine ⟨l,?_,rfl,⟨?_,?_,?_⟩,?_⟩
  · change 2 ≤ (term n).lower.size;unfold Source.size;omega
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  · intro p hp
    change p ∈ [(f,arr)] at hp
    rw [List.mem_singleton] at hp;subst p
    change decide (LamOK cert.table ⟨(nest n).bind [], (Expr.atom 2 0).skeleton,2⟩ f arr) = true
    apply decide_eq_true
    refine ⟨Nat.le_refl _,(fork n).1,rfl,fun _ h => h⟩
  · change Has cert.table (.node f 0 .nil) [f]
    decide

#print axioms accepted
#print axioms fork
end Depth.Fast.Branching
