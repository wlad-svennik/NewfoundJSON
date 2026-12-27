import LazyPay
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B : Nat} {p : Port}
theorem combinePay (ck : Checks L.prog c) (ok : Depth.mergeCall c f a)
    (hx : At (Val L c) (c.kid a 0) x m) (hy : At (Val L c) (c.kid a 1) y n) :
    paid L c B (m+n) 0 (combine x y) (c.ret f a) := by
  unfold combine
  split
  · rename_i xs i ex _
    subst x
    split
    · rename_i ys j ey _
      subst y
      obtain ⟨_,k,v⟩ := hx
      obtain ⟨_,l,u⟩ := hy
      obtain ⟨d,g⟩ := ok _ k _ l v.objInv.1 u.objInv.1
      obtain ⟨t,b,r⟩ := merge_pay ck.2.1 d v u (depth (fields ys))
      exact weaken (ret ⟨_,g,r⟩) b (Nat.le_refl _)
    · exact fail
  · exact fail

set_option maxHeartbeats 650000 in
theorem primPay {o} {go : Next (.fn o) x}
    (ck : Checks L.prog c) (ih : NextOK L c B go)
    (dem : (f,a) ∈ c.calls) (builtin : Builtin o) (hk : f.k = cat o)
    (le : m ≤ B) (v : Val L c a x m) :
    paid L c (rate L B) (W c f.h.length+m) (8*(W c f.h.length+m))
      (primitive o x go) (c.ret f a) := by
  have audit := Depth.checked ck dem
  have ll : ∀ t ∈ [a], c.link f t (c.ret f a) := by
    intro t h; simp only [List.mem_singleton] at h;subst t; exact ⟨dem,fun _ g => g⟩
  by_cases lazy : o ∈ ["If","And","Or"] ∧ ∃ xs, x = arr xs
  · exact lazyPay ck ih lazy.1 hk ll le (.done ⟨_,.head _,v⟩) lazy.2
  unfold primitive
  split
  · exact False.elim (lazy ⟨by simp,⟨[_,_,_],rfl⟩⟩)
  · exact False.elim (lazy ⟨by simp,⟨[_,_],rfl⟩⟩)
  · exact False.elim (lazy ⟨by simp,⟨[_,_],rfl⟩⟩)
  · change f.k = K.merge at hk
    simp only [Depth.audit,hk,decide_eq_true_eq] at audit
    obtain ⟨t,l,_,_,rfl,s⟩ := Val.arrInv (xs:=[_,_]) v
    cases s with | cons g s =>
    cases s with | cons r s =>
    cases s
    exact weaken (combinePay ck (audit t l) g.2 r.2) (by omega) (by omega)
  · change f.k = K.map at hk
    simp only [Depth.audit,hk,decide_eq_true_eq] at audit
    split
    · exact ok ⟨_,audit.1,V.pack (.part rfl audit.2.1 ⟨_,audit.2.2,v⟩)⟩
    · exact fail
  · change f.k = K.fold at hk
    simp only [Depth.audit,hk,decide_eq_true_eq] at audit
    obtain ⟨_,_,ret,allow,g⟩ := audit
    split
    · exact ok ⟨_,ret,V.pack (.reducer rfl allow ⟨_,g,v⟩)⟩
    · exact fail
  · change f.k = K.filter at hk
    simp only [Depth.audit,hk,decide_eq_true_eq] at audit
    split
    · exact ok ⟨_,audit.1,V.pack (.predicate rfl audit.2.1 ⟨_,audit.2.2,v⟩)⟩
    · exact fail
  · unfold dataPrimitive
    split
    · exact False.elim ((by decide : ¬ Builtin "Keys") builtin)
    · exact False.elim ((by decide : ¬ Builtin "Join") builtin)
    · split
      · rename_i h
        have ht : f.k = K.test := by
          rw [hk]
          unfold tags at h;split at h <;> try contradiction
          unfold cat; split <;> try contradiction
          rfl
        simp only [Depth.audit,ht,decide_eq_true_eq] at audit
        split
        · exact weaken (ok (testResult (a:=x) audit builtin (by assumption))) (by omega) (Nat.le_refl _)
        · exact fail
      · exact fail
end Carry
