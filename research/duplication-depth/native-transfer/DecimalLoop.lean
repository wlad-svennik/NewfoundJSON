import Divide
namespace Carry.Bit
open Bridge
theorem chars (s : String) : s.length ≤ s.utf8ByteSize := by
  cases s with
  | mk xs =>
    change xs.length ≤ String.utf8ByteSize.go xs
    induction xs with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      have := c.utf8Size_pos;rw [List.length_cons,String.utf8ByteSize.go];omega

abbrev State := MProd Nat (MProd Bool (MProd Nat (MProd Bool (MProd Nat (MProd Bool Bool)))))
def init : State := ⟨0,false,0,false,0,false,false⟩
def advance (c : Char) (r : State) : Except String (ForInStep State) :=
  let ⟨a,dot,e,en,f,ex,m⟩ := r
  if c.isDigit then
    let v := c.toNat - 48
    if ex then .ok (.yield ⟨a,dot,e*10+v,en,f,ex,m⟩)
    else if dot then .ok (.yield ⟨a*10+v,dot,e,en,f+1,ex,m⟩)
    else .ok (.yield ⟨a*10+v,dot,e,en,f,ex,m⟩)
  else if c == '.' then .ok (.yield ⟨a,true,e,en,f,ex,m⟩)
  else if c == 'e' || c == 'E' then .ok (.yield ⟨a,dot,e,en,f,true,m⟩)
  else if c == '-' then
    if ex then .ok (.yield ⟨a,dot,e,true,f,ex,m⟩)
    else .ok (.yield ⟨a,dot,e,en,f,ex,true⟩)
  else if c != '+' then .error "bad decimal"
  else .ok (.yield ⟨a,dot,e,en,f,ex,m⟩)

def expo (r : State) : Int :=
  (if r.2.2.2.1 then -(r.2.2.1 : Int) else r.2.2.1) - r.2.2.2.2.1

def finish (s : String) (r : State) : Except String Num.Q :=
  let k := expo r
  let minus := r.2.2.2.2.2.2
  if r.1 == 0 || k < -(s.length : Int)-325 then .ok ⟨0,1,minus⟩
  else if k > 309 then .error "number out of range"
  else
    let q := Num.scale10 r.1 k
    Num.binary {q with n := if minus then -q.n else q.n}

theorem parse_eq (s : String) :
    Num.parse s = (forIn s.toList init advance >>= finish s) := by
  simp only [Num.parse,finish,expo,init,advance,bind,Except.bind,pure,Except.pure]
  rfl

def small (i : Nat) (r : State) : Prop :=
  r.1 < 10^i ∧ r.2.2.1 < 10^i ∧ r.2.2.2.2.1 ≤ i

theorem advance_small {r i} (c : Char) (h : small i r) :
    advance c r = .error "bad decimal" ∨
      ∃ z, advance c r = .ok (.yield z) ∧ small (i+1) z := by
  have dbl := Nat.pow_pos (by decide : 0 < 10) (n:=i)
  obtain ⟨a,dot,e,en,f,ex,m⟩ := r
  have digit (hc : c.isDigit = true) : c.toNat-48 < 10 := by
    have t : c.val ≤ 57 := by simp [Char.isDigit] at hc;exact hc.2
    have : c.toNat ≤ 57 := t
    omega
  simp only [advance,small] at *
  split
  · rename_i hc
    have := digit hc
    repeat' first | (right;refine ⟨_,rfl,?_⟩;simp only [Nat.pow_succ];omega) | split
  · repeat' first | (left;rfl) | (right;refine ⟨_,rfl,?_⟩;simp only [Nat.pow_succ];omega) | split

def parseLoop (r : State) : List Char → Except String State × Nat
  | [] => (.ok r,0)
  | c::xs =>
    match advance c r with
    | .ok (.yield u) => let z := parseLoop u xs; (z.1,1+z.2)
    | .ok (.done u) => (.ok u,1)
    | .error s => (.error s,1)

theorem loop_ok {r i} (xs : List Char) (h : small i r) :
    (parseLoop r xs).1 = forIn xs r advance ∧
    (parseLoop r xs).2 ≤ xs.length ∧
    ∀ v, (parseLoop r xs).1 = .ok v → small (i+xs.length) v := by
  induction xs generalizing r i with
  | nil => exact ⟨rfl,Nat.le_refl _,by intro v e;cases e;exact h⟩
  | cons c cs ih =>
    rw [parseLoop,List.forIn_cons]
    rcases advance_small c h with err|⟨u,hu,k⟩
    · rw [err];exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _),by intros;contradiction⟩
    rw [hu]
    obtain ⟨a,b,f⟩ := ih k
    simp only [bind,Except.bind,List.length_cons]
    refine ⟨a,by omega,?_⟩
    rw [show i+(cs.length+1) = i+1+cs.length by omega];exact f

theorem scaling {s : String} {r} (ok : (parseLoop init s.toList).1 = .ok r)
    (lo : ¬(r.1 == 0 || decide (expo r < -(s.length : Int)-325)) = true)
    (hi : ¬expo r > 309) :
    r.1 < 10^s.utf8ByteSize ∧ (expo r).toNat ≤ 309 ∧ (-expo r).toNat ≤ s.utf8ByteSize + 325 := by
  have h := (loop_ok (i:=0) (r:=init) s.toList (by unfold small init;decide)).2.2 _ ok
  have ha : r.1 < 10^s.length := by simpa using h.1
  simp at lo
  have := chars s
  exact ⟨Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) this),by omega,by omega⟩
#print axioms parse_eq
#print axioms scaling
end Carry.Bit
