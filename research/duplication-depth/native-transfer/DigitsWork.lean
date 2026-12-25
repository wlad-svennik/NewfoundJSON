import DecimalLoop
namespace Carry.Bit
def limb (n : Nat) := n.log2+1
theorem fit (n : Nat) : n < 2^limb n := Nat.lt_log2_self
theorem limb_min {a n} (p : 0 < n) (h : a < 2^n) : limb a ≤ n :=
  Depth.bits_min (x:=(a:Int)) p h

def digitsOut (w : Nat) : Nat → Nat → List Char → List Char × Nat
  | 0,_,xs => (xs,1)
  | f+1,n,xs =>
    let u := divide w 10 w n
    let z := u.r.digitChar::xs
    if u.q = 0 then (z,2+u.time)
    else
      let v := digitsOut w f u.q z
      (v.1,2+u.time+v.2)

theorem emit {w n b} (f xs) (base : 4 ≤ w) (lim : n < 2^w)
    (pos : 0 < b) (digits : n < 10^b) :
    (digitsOut w f n xs).1 = Nat.toDigitsCore 10 f n xs ∧
    (digitsOut w f n xs).2 ≤ (3+w*(w+4))*b+1 := by
  induction f generalizing n xs b with
  | zero => exact ⟨rfl,by rw [digitsOut];dsimp only;omega⟩
  | succ f ih =>
    have t := divide_ok (d:=10) (w:=w)
      (Nat.lt_of_lt_of_le (by decide : 10 < 2^4) (Nat.pow_le_pow_right (by decide) base))
      (by decide) lim
    dsimp only at t
    cases b with
    | zero => contradiction
    | succ b =>
      rw [digitsOut,Nat.toDigitsCore.eq_2]
      dsimp only
      rw [t.1,t.2.1,t.2.2,Nat.mul_succ (3+w*(w+4))]
      split
      · exact ⟨rfl,by dsimp only;omega⟩
      rename_i h
      rw [Nat.pow_succ] at digits
      have k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr digits
      have p : 0 < b := by
        by_cases e : 0 < b
        · exact e
        have z : b = 0 := by omega
        rw [z,Nat.pow_zero] at k;omega
      obtain ⟨a,c⟩ := ih ((n%10).digitChar::xs)
        (Nat.lt_of_le_of_lt (Nat.div_le_self n 10) lim) p k
      exact ⟨a,by dsimp only;omega⟩

def writeNat (n : Nat) : String × Nat :=
  let z := digitsOut (limb n+4) (n+1) n []
  (String.mk z.1,z.2)

theorem print_ok (n) :
    (writeNat n).1 = n.repr ∧ (writeNat n).2 ≤ (3+(limb n+4)*(limb n+4+4))*limb n+1 := by
  have h := fit n
  have e := emit (n+1) [] (by omega : 4 ≤ limb n+4)
    (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    (by unfold limb;omega) (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_left (by decide) _))
  exact ⟨congrArg String.mk e.1,e.2⟩

/-- One decimal accumulation step, executed by the binary algorithms. -/
def digitIn (w a d : Nat) : Run :=
  let m := times w a 4 10
  let u := add (w+w) m.1 d 0
  (u.1,m.2+u.2+1)

theorem read_ok {w a d} (hw : 4 ≤ w) (ha : a < 2^w) (hd : d < 10) :
    digitIn w a d = (a*10+d,1+4*(w+w+2)+(w+w+1)+1) := by
  have ht := Nat.lt_of_lt_of_le (by decide : 10 < 2^4)
    (Nat.pow_le_pow_right (by decide) hw)
  have t := times_ok ha (by decide : 10 < 2^4) hw
  have m := Nat.mul_lt_mul_of_lt_of_lt ha ht
  rw [← Nat.pow_add] at m
  have q := add_ok (w+w) (a*10) d 0 m
    (Nat.lt_trans hd (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega)))) (by decide)
  simp only [digitIn,t.1,t.2,q.1,q.2,Nat.add_zero]

#print axioms print_ok
#print axioms read_ok
end Carry.Bit
