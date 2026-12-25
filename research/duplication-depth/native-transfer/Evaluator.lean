import Direct
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B : Nat} {p : Port}

theorem valuePay {h : CallsEnd x} (ih : Down L c B (children _ h)) (le : m ≤ B)
    (u : At (Val L c) p x m) :
    paid L c (rate L B) m (8*m-2) (recE _ h) p := by
  have pos := value_pos u
  have sz := jobFits (.done u) le
  obtain ⟨t,k,v⟩ := u
  cases v.view with
  | lit | prim | lam =>
    rw [unfoldE]; exact ⟨single sz,_,Nat.le_refl _,by change 1 + _ ≤ _;omega,_,k,v⟩
  | reducer hk ok a => exact reducerPay ih le k hk ok a
  | predicate hk ok a => exact predicatePay ih le k hk ok a
  | part hk ok a => exact partPay ih le k hk ok a
  | array hk len tw s =>
    rw [unfoldE];exact payArray ih k hk len tw le (s.mono fun _ _ _ h => ⟨h.1,.done h.2⟩)
  | obj hk s a =>
    exact payObj ih k hk le sz (s.mono fun _ _ _ h => ⟨h.1,.done h.2⟩) a

theorem jobPay {h : CallsEnd x} (ck : Checks L.prog c)
    (ih : Down L c B (children _ h)) (ih2 : ∀ y (r : Calls x y), Down L c B (children _ (h.inv r)))
    (le : m ≤ B) (u : Job L c p x m) :
    paid L c (rate L B) m (8*m-1) (recE _ h) p := by
  have pos := job_pos u
  have sz := jobFits u le
  cases u with
  | done g => exact weaken (valuePay ih le g) (Nat.le_refl _) (by omega)
  | ref _ g =>
    rw [unfoldE]
    change Pay L _ _ _ (Count.add [_] (node (.ref _ _) _)) _
    rw [node]
    refine weaken (tick sz (post ((ih _ .global).val le g) ?_)) (Nat.le_refl _) (by omega)
    rintro ⟨_,_⟩ _ _ v;exact ret v
  | app l f a => rw [unfoldE];exact appPay ck ih l le f a
  | neg l v => exact negative ih le v l
  | bin op l f a => exact binaryPay op (ih2 _ .actual) le f a l
  | array k hk tw s =>
    obtain ⟨l,r⟩ := rowTasks s
    rw [List.length_range] at l
    rw [unfoldE]
    exact weaken (payArray ih k hk l tw le r) (Nat.le_refl _) (by omega)
  | obj k hk s =>
    obtain ⟨_,_,rfl,l,r⟩ := fields_split s
    exact weaken (payObj ih k hk (by omega) sz l r) (by omega) (by omega)

theorem evaluatorAux (ck : Checks L.prog c) (x : E) (h : CallsEnd x) :
    Safe L c B (recE _ h) ∧ Down L c B (children _ h) := by
  induction h with
  | intro x g ih =>
    have down : Down L c B (children x (Acc.intro _ g)) := fun y r => (ih y r).1
    refine ⟨⟨fun l v => jobPay ck down (fun y r => (ih y r).2) l v,
      fun l v => valuePay down l v,?_,?_⟩,down⟩
    · intro _ _ _ eq l v
      dsimp only at eq;subst x;rw [unfoldE]; exact payFields down l v
    · intro _ _ _ eq l v
      dsimp only at eq;subst x;rw [unfoldE]; exact payPlain down l v

theorem evaluator (ck : Checks L.prog c) (h : CallsEnd x)
    (le : m ≤ B) (u : Job L c p x m) :
    paid L c (rate L B) m (8*m-1) (recE _ h) p :=
  (evaluatorAux ck _ h).1.job le u
end Carry
