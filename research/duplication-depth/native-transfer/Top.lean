import Globals
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B : Nat} {p : Port}

def allowance (c : C) (u : Expr) (h : H) (m : Nat) := u.skeleton.units * W c h.length + m
theorem enough {u : Expr} {σ δ g} {γ : Depth.Env} {h : H} {ds}
    (ck : Checks L.prog c) (same : Same L ds x u)
    (gs : Globals g δ) (pr : Progress δ σ) (ok : accepts g ds x = true)
    (s : Slots L (Val L c) (refs σ) (ports c γ) u.uses m)
    (v : valid c γ (u.skeleton.label h) (.one p) = true)
    (le : allowance c u h m ≤ B) :
    paid L c (rate L B) (allowance c u h m) (8*allowance c u h m)
      (Clock.execute σ ds x gs pr ok) p := by
  induction same generalizing σ δ g m γ h p with
  | done sh =>
    obtain ⟨k,l,r⟩ := compile (t:=sc 0) (p:=p) (sh σ) s v
    rw [Clock.execute]
    unfold allowance at le ⊢
    refine weaken (post (evaluator ck _ (by omega) r) ?_) l (by omega)
    rintro ⟨_,_⟩ _ _ z;exact ret z
  | @more rhs y i z b ds x j sh eq _ ih =>
    simp only [Expr.uses] at s
    obtain ⟨a,d,rfl,s1,s2⟩ := seqAppend s
    simp only [Expr.skeleton,Depth.E.label] at v
    rw [valid] at v
    obtain ⟨⟨ln,fn⟩,arg⟩ := (Bool.and_eq_true_iff.mp v).imp_left Bool.and_eq_true_iff.mp
    have lnk := of_decide_eq_true ln
    obtain ⟨⟨mem,_⟩,cap⟩ := Depth.node_ok.mp fn
    obtain ⟨slots,_⟩ := cap_info s1 cap
    obtain ⟨k,l,r⟩ := compile (t:=sc 0) (p:=c.res rhs.site h) (sh σ) s2 arg
    have room : 1+(k + allowance c b h a) ≤
        allowance c (.app j (.lam i (.name z) b) rhs) h (a+d) := by
      simp only [allowance,Expr.skeleton,Depth.E.units,T.pad,if_true,Nat.add_mul,Nat.one_mul]
      have := wpos c h.length;omega
    have he : scanDepth g blank 0 y = true ∧ accepts (addName g z) ds x = true := by
      simp only [accepts,Bool.and_eq_true] at ok
      exact ⟨ok.1.2,ok.2⟩
    rw [Clock.execute]
    refine charge (m:=k+allowance c b h a) (i:=8*k-1+8*(k+allowance c b h a))
      ?_ (by omega) ?_ (fun _ _ _ => id)
    · apply bindPay (evaluator ck (Native.accessible gs pr he.1) (by omega) r)
      rintro ⟨u,hu⟩ n l' ⟨t,ht,vt⟩
      obtain ⟨dem,sub⟩ := lnk _ mem _ ht
      have ok' := Depth.checked ck dem
      simp only [Depth.audit,T.atH,eq.1,decide_eq_true_eq] at ok'
      obtain ⟨_,po,body,out⟩ := ok'
      obtain ⟨j',l'',slots'⟩ := saveSlots (u:=b.uses) (z:=z) eq.2 ck.1 slots vt po
      have bound : allowance c b h j' ≤ n + allowance c b h a := by unfold allowance;omega
      have ch := ih (γ:=some (T.atH ⟨.lam,i,[],b.skeleton.units⟩ h)) (h:=h) (p:=c.res b.site h) (more_globals gs he.1 z) (Native.cache pr hu z) he.2 slots' body
        (by change allowance c b h j' ≤ B;omega)
      refine weaken (post (narrow ch (fun _ k => sub _ (out _ k))) ?_) bound (by omega)
      rintro ⟨_,_⟩ _ _ k;exact ret k
    · have eq := Nat.mul_le_mul_left (rate L B) room
      rw [Nat.mul_add,Nat.mul_one] at eq
      have := margin L B;omega
end Carry
