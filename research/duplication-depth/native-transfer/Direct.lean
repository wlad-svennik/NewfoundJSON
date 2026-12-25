import ArithPay
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B : Nat} {p q r : Port} {d : H}
theorem direct {o} {h : CallsEnd (.ap (.fn o) x)}
    (no : o ∉ ["If","And","Or"]) :
    recE _ h = Count.add [.ap (.fn o) x] (Count.add [.fn o] (eager _ _ _ .builtin (children _ h))) := by
  rw [unfoldE]
  change Count.add [.ap (.fn o) x] (node (.ap (.fn o) x) _) = _
  rw [node]
  change Count.add [.ap (.fn o) x] (recE (.fn o) _ >>= _) = _
  rw [op]
  change Count.add [.ap (.fn o) x] (Count.add [.fn o] (applyFn _ _ _ .builtin _)) = _
  rw [applyFn.eq_1,dif_neg no,unitBind]
  rfl

theorem negative {h : CallsEnd (.ap (.fn "neg") x)}
    (ih : Down L c B (children _ h)) (le : 1+m ≤ B) (u : Job L c q x m)
    (link : ∀ f ∈ q, Depth.numTag d f (sc d.length) ∈ p) :
    paid L c (rate L B) (1+m) (8*(1+m)-1) (recE _ h) p := by
  rw [direct (by decide),eager]
  refine weaken (tick (jobFits (.neg link u) le) (tick (fnFits (by decide)) (postExtra (j:=1) ((ih _ .actual).job (by omega) u) ?_))) (by omega) (by omega)
  rintro ⟨v,hv⟩ j lj ⟨f,k,g⟩
  obtain ⟨i,hi,l,dig⟩ := g.credit
  refine post (tick (callPrim (by decide) g (by omega)) (scalarPay (L:=L) (Or.inr rfl) (link f k) hi
    (Nat.le_trans (Nat.mul_le_mul_right _ (Depth.Wanti c (by omega))) l)
    (fun strict => ⟨fun _ => dig strict, by simp [maths]⟩))) ?_
  rintro ⟨_,_⟩ _ _ k;exact ret k

theorem binaryPay {o} {h : CallsEnd (binary o x y)}
    (op : Bin o)
    (ih : Down L c B (children _ (h.inv .actual)))
    (le : 1+n+m ≤ B) (u : Job L c q x n) (v : Job L c r y m)
    (link : ∀ f ∈ q, ∀ a ∈ r, Depth.numTag d f a ∈ p) :
    paid L c (rate L B) (1+n+m) (8*(1+n+m)-1) (recE _ h) p := by
  have no : o ∉ ["If","And","Or"] := by
    simp [Bin] at op
    rcases op with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  unfold binary at *
  rw [direct no,eager]
  refine weaken (tick (jobFits (.bin op link u v) le) (tick (fnFits (binWidth op)) (postExtra (j:=1) (pairPay ih (by omega) u v) ?_))) (by omega) (by omega)
  rintro ⟨v,hv⟩ j lj ⟨m,n,xx,yy,rfl,e,⟨f,k,vx⟩,a,g,vy⟩
  change v = arr [xx,yy] at e;subst v
  obtain ⟨i,hi,l,dx⟩ := vx.credit
  obtain ⟨j,hj,r,dy⟩ := vy.credit
  have sz : Charged L (rate L B) (E.ap (.fn o) (arr [xx,yy])) := by
    have h := room L B
    refine ⟨fits (m:=m+n) ?_ (by omega),?_⟩
    · have := vx.tree;have := vy.tree
      simp only [arr,List.foldr,nodes,Nat.mul_add];omega
    · intro strict
      have := vx.span strict h.1 (by omega)
      have := vy.span strict h.1 (by omega)
      have := binWidth op
      have := wide (rate L B)
      simp only [width,arr,List.foldr,keyWidth];omega
  refine post (tick sz (scalarPay (L:=L) (c:=c) (Or.inl op) (link f k a g) (by omega : 0 < i+j) ?_ ?_)) ?_
  · rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ (Depth.Wanti c (by omega))) l)
      (Nat.le_trans (Nat.mul_le_mul_right _ (Depth.Wanti c (by omega))) r)
  · intro strict
    have p : 0 < chunk L := by have := floorChunk L;omega
    constructor
    · exact fun _ => Nat.zero_le _
    · intro _ _ eq _
      cases arr_inj eq
      have := Nat.mul_pos p hi
      have := Nat.mul_pos p hj
      exact ⟨_,_,dx strict,dy strict,by rw [Nat.mul_add];omega,fun _ => by rw [Nat.mul_add];exact Nat.le_refl _⟩
  rintro ⟨_,_⟩ _ _ k;exact ret k

theorem partPay {h : CallsEnd (.ap (.fn "Map") x)}
    (ih : Down L c B (children _ h)) (le : W c t.h.length+m ≤ B)
    (k : t ∈ p) (hk : t.k = K.part) (ok : c.allowed t 0 = true)
    (u : At (Val L c) (c.kid t 0) x m) :
    paid L c (rate L B) (W c t.h.length+m) (8*(W c t.h.length+m)-2) (recE _ h) p := by
  have wh := wpos c t.h.length
  rw [direct (by decide),eager]
  apply weaken (tick (jobFits (.done ⟨_,k,V.pack (.part hk ok u)⟩) le) (tick (i:=8*m-2+1) (fnFits (by decide)) _)) (Nat.le_refl _) (by omega)
  refine over (postExtra (j:=1) (q:=fun v j => ∃ g, v.val = .ap (.fn "Map") g ∧ At (Val L c) (c.kid t 0) g j)
     ((ih _ .actual).val (by omega) u) ?_) ?_
  · rintro ⟨v,_⟩ j lj g
    have sz : Charged L (rate L B) (.ap (.fn "Map") v) :=
      callPrim (by decide) g.choose_spec.2 (by omega)
    dsimp only
    rw [dispatch.eq_2,primitive.eq_5]
    split
    · exact ⟨single sz,_,Nat.le_refl _,by simp [Count.add,Count.ok,Nat.add_comm],_,rfl,g⟩
    · exact ⟨single sz,by simp [Count.add,Count.error]⟩
  · rintro v _ _ ⟨g,e,r⟩
    unfold Output; rw [e]
    exact ⟨_,k,V.pack (.part hk ok r)⟩

theorem predicatePay {h : CallsEnd (.ap (.fn "Filter") x)}
    (ih : Down L c B (children _ h)) (le : W c t.h.length+m ≤ B)
    (k : t ∈ p) (hk : t.k = K.select) (ok : c.allowed t 0 = true)
    (u : At (Val L c) (c.kid t 0) x m) :
    paid L c (rate L B) (W c t.h.length+m) (8*(W c t.h.length+m)-2) (recE _ h) p := by
  have wh := wpos c t.h.length
  rw [direct (by decide),eager]
  apply weaken (tick (jobFits (.done ⟨_,k,V.pack (.predicate hk ok u)⟩) le) (tick (i:=8*m-2+1) (fnFits (by decide)) _)) (Nat.le_refl _) (by omega)
  refine over (postExtra (j:=1) (q:=fun v j => ∃ g, v.val = .ap (.fn "Filter") g ∧ At (Val L c) (c.kid t 0) g j)
     ((ih _ .actual).val (by omega) u) ?_) ?_
  · rintro ⟨v,_⟩ j lj g
    have sz : Charged L (rate L B) (.ap (.fn "Filter") v) :=
      callPrim (by decide) g.choose_spec.2 (by omega)
    dsimp only
    rw [dispatch.eq_2,primitive.eq_7]
    split
    · exact ⟨single sz,_,Nat.le_refl _,by simp [Count.add,Count.ok,Nat.add_comm],_,rfl,g⟩
    · exact ⟨single sz,by simp [Count.add,Count.error]⟩
  · rintro v _ _ ⟨g,e,r⟩
    unfold Output; rw [e]
    exact ⟨_,k,V.pack (.predicate hk ok r)⟩

theorem reducerPay {h : CallsEnd (.ap (.fn "Fold") x)}
    (ih : Down L c B (children _ h)) (le : W c t.h.length+m ≤ B)
    (k : t ∈ p) (hk : t.k = K.reducer) (ok : c.allowed t 0 = true)
    (u : At (Val L c) (c.kid t 0) x m) :
    paid L c (rate L B) (W c t.h.length+m) (8*(W c t.h.length+m)-2) (recE _ h) p := by
  have wh := wpos c t.h.length
  rw [direct (by decide),eager]
  apply weaken (tick (jobFits (.done ⟨_,k,V.pack (.reducer hk ok u)⟩) le) (tick (i:=8*m-2+1) (fnFits (by decide)) _)) (Nat.le_refl _) (by omega)
  refine over (postExtra (j:=1) (q:=fun v j => ∃ g, v.val = .ap (.fn "Fold") g ∧ At (Val L c) (c.kid t 0) g j)
     ((ih _ .actual).val (by omega) u) ?_) ?_
  · rintro ⟨v,_⟩ j lj g
    have sz : Charged L (rate L B) (.ap (.fn "Fold") v) :=
      callPrim (by decide) g.choose_spec.2 (by omega)
    dsimp only
    rw [dispatch.eq_2,primitive.eq_6]
    split
    · exact ⟨single sz,_,Nat.le_refl _,by simp [Count.add,Count.ok,Nat.add_comm],_,rfl,g⟩
    · exact ⟨single sz,by simp [Count.add,Count.error]⟩
  · rintro v _ _ ⟨g,e,r⟩
    unfold Output; rw [e]
    exact ⟨_,k,V.pack (.reducer hk ok r)⟩
end Carry
