import Cost
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B K i : Nat}

theorem seqBind {α β : Type} {r : Count α} {f : α → Count β}
    {p : α → Nat → Prop} {q : β → Nat → Prop} {z}
    (h : Pay L K m i r p)
    (k : ∀ x u, u ≤ m → p x u → Pay L K (u+n) z (f x) q) :
    Pay L K (m+n) (i+z) (r >>= f) q := bindPay h k

theorem over {α} {r : Count α} {p q : α → Nat → Prop}
    (h : Pay L K m i r p) (k : ∀ x u, u ≤ m → p x u → q x (n+u)) :
    Pay L K (n+m) i r q := by
  cases r <;> simp only [Pay,Nat.mul_add] at *
  · obtain ⟨sm,_,l,b,v⟩ := h
    refine ⟨sm,_,?_,?_,k _ _ l v⟩
    · omega
    · rw [Nat.mul_add];omega
  · exact ⟨h.1,by omega⟩

abbrev Tasks (L : Layout) (c : C) (t : T) (f : E → E) :=
  Seq (fun i x n => c.allowed t i = true ∧ Job L c (c.kid t i) (f x) n)

theorem walkPay {all xs acc : List E} {f : E → E}
    {go : ∀ x, x ∈ all → Result (f x)} {sub : xs ⊆ all} {inv}
    (allIH : ∀ x h j m, m ≤ B → Job L c (c.kid t j) (f x) m →
      paid L c K m (8*m-1) (go x h) (c.kid t j))
    (le : m ≤ B) (s : Tasks L c t f i xs m) :
    Pay L K m (8*m) (walk f go xs acc sub inv)
      (fun y n => ∃ ys, y.val = acc.reverse ++ ys ∧ ys.length = xs.length ∧
         Rows (Val L c) c t i ys n) := by
  induction xs generalizing i acc m with
  | nil =>
    cases s
    exact ok ⟨[],by simp,rfl,.nil⟩
  | cons x xs ih =>
    cases s with
    | @cons _ _ a _ b g r =>
      rw [walk]
      apply weaken (m:=a+b) (i:=8*a-1+8*b) _ (Nat.le_refl _) (by omega)
      apply bindPay (allIH _ _ _ _ (by omega) g.2)
      rintro ⟨v,hv⟩ u _ h
      apply over (n:=u) (ih (sub:=fun _ h => sub (.tail _ h)) (acc:=v::acc)
        (inv:=_) (by omega) r)
      rintro y n _ ⟨ys,eq,len,s⟩
      exact ⟨v::ys,by simpa using eq,by simp [len],.cons ⟨g.1,h⟩ s⟩

theorem itemsPay {xs : List E} {f : E → E}
    {go : ∀ x, x ∈ xs → Result (f x)}
    (ih : ∀ x h j m, m ≤ B → Job L c (c.kid t j) (f x) m →
      paid L c K m (8*m-1) (go x h) (c.kid t j))
    (le : m ≤ B) (s : Tasks L c t f 0 xs m) :
    Pay L K m (8*m) (mapItems f xs go)
      (fun y n => y.val.length = xs.length ∧ Rows (Val L c) c t 0 y.val n) := by
  refine mono (walkPay (go:=go) (sub:=fun _ g => g) (acc:=[]) (inv:=fun _ g => g)
    ih le s) (Nat.le_refl _) (Nat.le_refl _) ?_
  rintro y n _ ⟨ys,eq,l,r⟩
  simpa [eq] using And.intro l r

theorem rowTasks {xs ks} (h : Work L c (.row t i ks) (arr xs) m) :
    ks.length = xs.length ∧ Tasks L c t id i xs m := by
  induction xs generalizing i ks m with
  | nil => cases h; exact ⟨rfl,.nil⟩
  | cons z zs ih =>
    change Work _ _ _ (.cell none z (arr zs)) _ at h
    cases h with
    | item ok g r =>
      obtain ⟨e,s⟩ := ih r
      exact ⟨by simp [e],.cons ⟨ok,g⟩ s⟩

theorem recognise (xs) : Native.asArray (arr xs) = some ⟨xs,rfl⟩ := by
  have aux : ∀ (ys a : List E) (h : ∀ bs, arr ys = arr bs → arr xs = arr (a.reverse ++ bs)),
      ∃ p, Native.arrayLoop (arr xs) (arr ys) a h = some ⟨a.reverse ++ ys,p⟩ := by
    intro ys
    induction ys with
    | nil => intro a h; rw [List.append_nil]; exact ⟨_,rfl⟩
    | cons y ys ih =>
      intro a h
      have k : ∀ bs, arr ys = arr bs → arr xs = arr ((y::a).reverse ++ bs) := by
        intro bs e
        simpa using h (y::bs) (congrArg (E.cell none y) e)
      obtain ⟨p,l⟩ := ih _ k
      have eq := h (y::ys) rfl
      refine ⟨eq,?_⟩
      change Native.arrayLoop (arr xs) (arr ys) (y::a) k = _
      rw [l]
      exact congrArg some (Subtype.ext (by simp))
  obtain ⟨_,h⟩ := aux xs [] (fun _ h => h)
  exact h
end Carry
