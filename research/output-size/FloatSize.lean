import FormatSize
namespace Wire.FP
open Bridge
set_option maxHeartbeats 1200000

abbrev State := MProd Nat (MProd Nat Nat)
def shrink (_ : Nat) (s : State) : Id (ForInStep State) :=
  let l := (s.snd.fst+9)/10
  let h := s.fst/10
  if h < l then .done s else .yield ⟨h,l,s.snd.snd+1⟩

def rounds : Std.Range := [:16]
def loop (s : State) (i : Nat) : State :=
  Std.Range.forIn'.loop (m:=Id) rounds (fun j _ => shrink j) s i
    (by simp [rounds];omega) (by simp [rounds])

theorem loop_size (s : State) (i : Nat) :
    (loop s i).fst ≤ s.fst ∧ (loop s i).snd.snd ≤ s.snd.snd + (16-i) := by
  unfold loop
  rw [Std.Range.forIn'.loop.eq_1]
  split
  · rename_i hi
    change i < 16 at hi
    by_cases stop : s.fst/10 < (s.snd.fst+9)/10 <;> simp only [shrink,stop,if_true,if_false,bind,Id.instMonad,pure]
    · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
    · have h := loop_size ⟨s.fst / 10, (s.snd.fst+9)/10, s.snd.snd+1⟩ (i+1)
      exact ⟨Nat.le_trans h.1 (Nat.div_le_self _ _),
        Nat.le_trans h.2 (by change s.snd.snd+1+(16-(i+1)) ≤ s.snd.snd+(16-i); omega)⟩
  · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
termination_by 16-i
decreasing_by omega

def finish (sign : String) (q : Int) (hi lo num den : Nat) : String :=
  let r := loop ⟨hi,lo,0⟩ 0
  let best := if r.snd.fst == r.fst then r.snd.fst
    else min r.fst (max r.snd.fst (Num.roundEven num (den*10^r.snd.snd)))
  sign ++ Num.format best (q + r.snd.snd)

theorem finish_size (sign : String) (q : Int) (hi lo num den : Nat)
    (hs : sign.utf8ByteSize ≤ 1) (hh : hi < 10^19) (hq : -400 ≤ q ∧ q ≤ 934) :
    (finish sign q hi lo num den).utf8ByteSize ≤ 26 := by
  let r := loop ⟨hi,lo,0⟩ 0
  have h : r.fst ≤ hi ∧ r.snd.snd ≤ 16 := loop_size ⟨hi,lo,0⟩ 0
  rw [finish,catBytes]
  apply Nat.le_trans (Nat.add_le_add hs (format_bound _ _ _ _)) (Nat.le_refl _)
  · split
    · rename_i eq
      rw [beq_iff_eq.mp eq]; exact Nat.lt_of_le_of_lt h.1 hh
    · exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (Nat.lt_of_le_of_lt h.1 hh)
  · change -400 ≤ q + (r.snd.snd:Int) ∧ q + (r.snd.snd:Int) ≤ 950
    omega

theorem rendered {x y : Num.Q} (h : Num.binary x = .ok y) :
    (Num.render y).utf8ByteSize ≤ 26 := by
  let sign := if Num.negative y then "-" else ""
  have hs : sign.utf8ByteSize ≤ 1 := by unfold sign; split <;> decide
  unfold Num.render
  by_cases zero : (y.n == 0) = true
  · simp only [zero,if_true,Id.run]
    change (sign ++ "0.0").utf8ByteSize ≤ 26
    rw [catBytes]
    change sign.utf8ByteSize + 3 ≤ 26
    omega
  simp only [zero,if_false]
  let a := y.n.natAbs
  let k := (a.log2 : Int) - y.d.log2
  let e := max (-1074) (k-52)
  let m := (a <<< (-e).toNat) / (y.d <<< e.toNat)
  let guess := k * 30103 / 100000
  let p := if a * 10^(-guess).toNat < y.d * 10^guess.toNat then guess-1
           else if a * 10^(-(guess+1)).toNat >= y.d * 10^(guess+1).toNat then guess+1
           else guess
  let q := p-16
  let unit := (10^(-q).toNat : Nat) <<< e.toNat
  let den := (4*10^q.toNat : Nat) <<< (-e).toNat
  let num := 4*m*unit
  let left := if m == 2^52 && e > -1074 then unit else 2*unit
  let lo := (num-left+m%2+den-1)/den
  have hk : -1074 ≤ k ∧ k ≤ 3071 := logs h
  have hp : guess-1 ≤ p ∧ p ≤ guess+1 := by unfold p; split <;> try split
                                            all_goals omega
  have hq : guess-17 ≤ q ∧ q ≤ guess-15 := by unfold q; omega
  change (finish sign q (upper m unit den) lo num den).utf8ByteSize ≤ 26
  apply finish_size _ _ _ _ _ _ hs
  · exact hi_bound a y.d k e q rfl hk (by unfold e;omega) hq.1
  · unfold guess at hq; omega
end Wire.FP
