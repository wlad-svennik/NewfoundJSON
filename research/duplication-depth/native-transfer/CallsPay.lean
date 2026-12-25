import DispatchPay
import FoldEval
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B : Nat} {p : Port}
theorem otherPay {go : Next y x}
    (ck : Checks L.prog c) (ih : NextOK L c B go)
    (dem : (f,a) ∈ c.calls) (vf : Val L c f y n)
    (va : Val L c a x m) (le : n+m ≤ B)
    (h1 : ∀ p b, y ≠ .lam p b) (h2 : ∀ o, y ≠ .fn o) (h3 : ∀ g, y ≠ .ap (.fn "Map") g)
    (h4 : ∀ g, y ≠ .ap (.fn "Fold") g) (h5 : ∀ g, y ≠ .ap (.fn "Filter") g) :
    paid L c (rate L B) (n+m) (8*(n+m)) (dispatch y x go) (c.ret f a) := by
  rw [dispatch.eq_6 _ _ _ (fun p b _ h _ => h1 p b h) (fun o _ h _ => h2 o h)
    (fun g _ h _ => h3 g h) (fun g _ h _ => h4 g h) (fun g _ h _ => h5 g h)]
  cases Native.asTable y with
  | none => exact fail
  | some z =>
    obtain ⟨⟨xs,fb⟩,he⟩ := z
    subst y
    obtain ⟨hk,_,_,rfl,d,h⟩ := vf.objInv
    have ok := Depth.checked ck dem
    simp only [Depth.audit,hk,decide_eq_true_eq] at ok
    exact weaken (projectPay ck ih ok d h va (by omega)) (by omega) (by omega)

theorem dispatchPay {go : Next y x}
    (ck : Checks L.prog c) (ih : NextOK L c B go)
    (dem : (f,a) ∈ c.calls) (vf : Val L c f y n)
    (va : Val L c a x m) (le : n+m ≤ B) :
    paid L c (rate L B) (n+m) (8*(n+m)) (dispatch y x go) (c.ret f a) := by
  cases vf.view with
  | prim builtin hk => exact primPay ck ih dem builtin hk (by omega) va
  | lam =>
    rw [dispatch.eq_1];split
    · exact fail
    · rename_i bs eq
      obtain ⟨u,b,r⟩ := beta ck dem vf va eq
      refine weaken (post ((ih _ (.beta eq)).job (by omega) r) ?_) b (by omega)
      rintro ⟨_,_⟩ _ _ k;exact ret k
  | reducer hk _ h =>
    obtain ⟨_,k,v⟩ := h
    cases e : Native.foldArgs x with
    | none => rw [dispatch.eq_4,e];exact fail
    | some z =>
      obtain ⟨⟨seed,xs⟩,he⟩ := z
      subst x
      have ok := Depth.checked ck dem
      simp only [Depth.audit,hk,decide_eq_true_eq] at ok
      exact foldPay ck ih ok k v va le
  | predicate hk _ h =>
    obtain ⟨_,k,v⟩ := h
    cases e : Native.asArray x with
    | none => rw [dispatch.eq_5,e];exact fail
    | some z =>
      obtain ⟨xs,he⟩ := z
      subst x
      have ok := Depth.checked ck dem
      simp only [Depth.audit,hk,decide_eq_true_eq] at ok
      exact filterPay ck ih (ok va.arrInv.1) k v va le
  | part hk _ h =>
    obtain ⟨_,k,v⟩ := h
    cases e : Native.asArray x with
    | none => rw [dispatch.eq_3,e];exact fail
    | some z =>
      obtain ⟨xs,he⟩ := z
      subst x
      have ok := Depth.checked ck dem
      simp only [Depth.audit,hk,decide_eq_true_eq] at ok
      exact mapPay ck ih (ok va.arrInv.1) k v va le
  | lit => apply otherPay ck ih dem vf va le <;> simp
  | @array _ xs => apply otherPay ck ih dem vf va le <;> cases xs <;> simp [arr, table]
  | @obj _ _ _ fb => apply otherPay ck ih dem vf va le <;> cases fb <;> simp [arr, table]
end Carry
