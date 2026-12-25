import CallsPay
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B : Nat} {p q r : Port}
theorem unitBind {α β : Type} (z : α) (k : α → Count β) :
    (pure z >>= k) = k z := by
  change Count.add [] _ = _
  cases k z <;> simp [Count.add]

def eager (x y g : E) (h : Run .eval x g) (go : Child (.ap x y)) : Result (.ap x y) := do
  let ⟨u,hu⟩ ← go y .actual
  let ⟨v,r⟩ ← Count.add [.ap g u] (dispatch g u (fun c hc => go c (.eager h hu hc)))
  return ⟨v,.strict h hu r⟩

theorem postExtra {α β : Type} {K i j : Nat} {p : α → Nat → Prop} {q : β → Nat → Prop}
    {r : Count α} {f : α → Count β} (h : Pay L K m i r p)
    (k : ∀ x u, u ≤ m → p x u → Pay L K u j (f x) q) : Pay L K m (i+j) (r >>= f) q :=
  bindPay (b:=0) h k

theorem fitCall (vf : Val L c f v n) (va : Val L c a y m) (le : n+m ≤ B) :
    Charged L (rate L B) (.ap v y) := by
  have h := room L B
  refine ⟨fits ?_ le,?_⟩
  · have := vf.tree;have := va.tree;rw [nodes,Nat.mul_add];omega
  · intro strict;rw [width,Nat.max_le]
    exact ⟨vf.span strict h.1 (by omega),va.span strict h.1 (by omega)⟩

theorem callPrim {o : String} (h : o.utf8ByteSize ≤ 6) (v : Val L c t x m) (le : m ≤ B) :
    Charged L (rate L B) (.ap (.fn o) x) := by
  have a := room L B
  refine ⟨fits ?_ le,?_⟩
  · have := v.tree;simp only [nodes];omega
  · intro strict;rw [width,Nat.max_le]
    exact ⟨(fnFits (L:=L) (B:=B) h).2 strict,v.span strict a.1 (by omega)⟩

theorem applyPay {go : Child (.ap x y)} {h : Run .eval x v}
    (ck : Checks L.prog c) (ih : Down L c B go)
    (link : ∀ a ∈ q, c.link f a p)
    (le : n+m ≤ B) (vf : Val L c f v n) (z : Job L c q y m) :
    paid L c (rate L B) (n+m) (8*m+(1+8*B)) (applyFn x y v h go) p := by
  have normal : paid L c (rate L B) (n+m) (8*m+(1+8*B)) (eager x y v h go) p := by
    unfold eager
    rw [Nat.add_comm n]
    apply bindPay (weaken ((ih _ .actual).job (by omega) z) (Nat.le_refl _) (by omega : 8*m-1 ≤ 8*m))
    rintro ⟨u,hu⟩ j l ⟨a,k,g⟩
    rw [Nat.add_comm j]
    refine post (tick (fitCall vf g (by omega)) (weaken (narrow (dispatchPay ck (go:=fun _ hc => go _ (.eager h hu hc))
      (fun _ hc => ih _ (.eager h hu hc)) (link a k).1 vf g (by omega)) (link a k).2)
      (Nat.le_refl _) (by omega))) ?_
    rintro ⟨_,_⟩ _ _ a;exact ret a
  unfold applyFn
  dsimp only
  split
  · rename_i op hv
    split
    · rename_i hop
      split
      · rename_i xs eq _
        subst y
        have inv : f.k = cat op ∧ n = W c f.h.length := by
          generalize he : E.fn op = vv at vf
          cases vf.view with
          | prim _ k => cases he; exact ⟨k,rfl⟩
          | @obj _ _ _ fb => cases fb <;> cases he
          | @array _ xs => cases xs <;> cases he
          | _ => cases he
        obtain ⟨hk,rfl⟩ := inv
        dsimp only
        refine post (p:=Output L c p) (weaken (post (lazyPay ck (go:=fun _ hc => go _ (.lazy hv hc))
          (fun _ hc => ih _ (.lazy hv hc)) hop hk link (by omega) z ⟨_,rfl⟩) ?_) (Nat.le_refl _) (by omega)) ?_
        · rintro ⟨_,_⟩ _ _ k;exact ret k
        · intro _ _ _ k;exact ret k
      · rw [unitBind];exact normal
    · rw [unitBind];exact normal
  · rw [unitBind];exact normal

theorem appPay {go : Child (.ap x y)}
    (ck : Checks L.prog c) (ih : Down L c B go)
    (link : ∀ f ∈ q, ∀ a ∈ r, c.link f a p)
    (le : 1+n+m ≤ B) (vf : Job L c q x n) (z : Job L c r y m) :
    paid L c (rate L B) (1+n+m) (8*(1+n+m)-1) (Count.add [.ap x y] (step _ go)) p := by
  change Pay L _ _ _ (Count.add [.ap x y] (node (.ap x y) go)) _
  rw [node]
  refine charge (tick (m:=n+m) (i:=8*n-1+(8*m+(1+8*B))) (jobFits (.app link vf z) le) ?_) (by omega)
    (by simp only [Nat.mul_add,Nat.mul_one];have := margin L B;omega) (fun _ _ _ => id)
  apply bindPay ((ih _ .callee).job (by omega) vf)
  rintro ⟨_,_⟩ _ _ ⟨_,k,v⟩
  exact applyPay ck ih (link _ k) (by omega) v z
end Carry
