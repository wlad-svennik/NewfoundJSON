import Mass
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
theorem seqRigid {xs : List E} {i} (s : Rows (Val L c) c t i xs n)
    (h : ∀ {u z k}, k ≤ n → Val L c u z k → Stable z) : Stable (arr xs) := by
  intro d
  rw [subArr]
  congr 1
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro z hz
  obtain ⟨_,_,l,_,u,_,v⟩ := s.all hz
  exact h l v d

theorem Val.stable (h : Val L c t x m) : Stable x := by
  induction m using Nat.strongRecOn generalizing t x with
  | ind m ih =>
    have w := wpos c t.h.length
    cases h.view with
    | lit | prim => intro; rfl
    | reducer _ _ r =>
      obtain ⟨_,_,v⟩ := r
      intro d; exact congrArg (E.ap (.fn "Fold")) (ih _ (by omega) v d)
    | predicate _ _ r =>
      obtain ⟨_,_,v⟩ := r
      intro d; exact congrArg (E.ap (.fn "Filter")) (ih _ (by omega) v d)
    | part _ _ r =>
      obtain ⟨_,_,v⟩ := r
      intro d; exact congrArg (E.ap (.fn "Map")) (ih _ (by omega) v d)
    | array _ _ _ s => exact seqRigid s fun l => ih _ (by omega)
    | @obj t xs n fb l k r o =>
      intro d
      have e : subFields d xs = xs := by
        unfold subFields
        refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
        intro z hz
        obtain ⟨_,_,le,_,_,_,v⟩ := r.all hz
        exact congrArg (Prod.mk z.1) (ih _ (by omega) v d)
      rw [subTable,e]
      cases o with
      | nil => rfl
      | some _ r =>
        obtain ⟨_,_,v⟩ := r
        exact congrArg (E.cell none (.obj (fields xs))) (ih _ (by omega) v d)
    | @lam p q b ρ r t n _ hp _ _ sh s _ =>
      have pay := Nat.mul_pos (show 0 < 1+t.w by omega) w
      intro d
      refine congrArg (E.lam p) (sh.rigid (d:=hide (names p) d) ?_).1
      intro z j hj a eq
      by_cases hz : z ∈ names p
      · simp [shadow,hz,replace,eq,hide]
      simp only [shadow,hz,if_false]
      obtain ⟨_,u,le,hv⟩ := s.all (x := (z,j)) (by simp [Depth.minusNames,← patNames hp,hj,hz])
      change Wrap L _ _ (ρ z) _ at hv
      rcases hv with ⟨_,_,v⟩|⟨name,y,he,_,_,_,v⟩
      · exact ih _ (by omega) v a
      · rw [he]; exact congrArg (E.ref name) (ih _ (by omega) v a)

abbrev Copied (L : Layout) (c : C) (j : Int) (t : T) (x : E) (m : Nat) :=
  ∃ k, (c.n+1)*k ≤ m ∧ Val L c (t.up j) x k

theorem shiftAt {j : Int} {i} (ck : Depth.copiesOK c) (cp : Depth.cp c t j)
    (ok : c.allowed t i = true)
    (h : At (Val L c) (c.kid t i) x n)
    (ih : ∀ {u}, Val L c u x n → Depth.cp c u j → Copied L c j u x n) :
    ∃ k, (c.n+1)*k ≤ n ∧ At (Val L c) (c.kid (t.up j) i) x k := by
  obtain ⟨u,hu,v⟩ := h
  obtain ⟨e,hk⟩ := (ck (t,j) cp).2 i (Depth.allowed_mem ok) ok u hu
  obtain ⟨_,b,h⟩ := ih v e
  exact ⟨_,b,_,hk,h⟩

theorem Val.copy (ck : Depth.copiesOK c) (h : Val L c t x m) {j : Int} (cp : Depth.cp c t j) :
    Copied L c j t x m := by
  induction m using Nat.strongRecOn generalizing t x with
  | ind m ih =>
    have w := wpos c t.h.length
    have fac : (c.n+1)*W c (t.up j).h.length ≤ W c t.h.length := by
      rw [T.up_len]; exact Depth.factor (ck (t,j) cp).1
    cases h.view with
    | lit k a b d => exact ⟨_,by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ fac,V.pack (.lit k a b d)⟩
    | prim b k => exact ⟨_,fac,V.pack (.prim b k)⟩
    | @reducer t x n k ok r =>
      obtain ⟨u,b,h⟩ := shiftAt ck cp ok r fun v => ih _ (by omega) v
      exact ⟨_,by rw [Nat.mul_add]; exact Nat.add_le_add fac b,
        V.pack (.reducer k (Depth.cpAllowed ok) h)⟩
    | @predicate t x n k ok r =>
      obtain ⟨u,b,h⟩ := shiftAt ck cp ok r fun v => ih _ (by omega) v
      exact ⟨_,by rw [Nat.mul_add]; exact Nat.add_le_add fac b,
        V.pack (.predicate k (Depth.cpAllowed ok) h)⟩
    | @part t x n k ok r =>
      obtain ⟨u,b,h⟩ := shiftAt ck cp ok r fun v => ih _ (by omega) v
      exact ⟨_,by rw [Nat.mul_add]; exact Nat.add_le_add fac b,
        V.pack (.part k (Depth.cpAllowed ok) h)⟩
    | @array t xs n k eq le r =>
      have aux : ∃ u, (c.n+1)*u ≤ n ∧ Rows (Val L c) c (t.up j) 0 xs u := by
        refine r.transport _ ?_
        rintro i z m _ l ⟨ok,g⟩
        obtain ⟨_,b,h⟩ := shiftAt ck cp ok g fun v => ih _ (by omega) v
        exact ⟨_,b,Depth.cpAllowed ok,h⟩
      obtain ⟨_,b,g⟩ := aux
      exact ⟨_,by rw [Nat.mul_add]; exact Nat.add_le_add fac b,V.pack (.array k eq le g)⟩
    | @obj t xs n fb l k r o =>
      have aux : ∃ u, (c.n+1)*u ≤ n ∧ Dicts (Val L c) L c (t.up j) 0 xs u := by
        refine r.transport _ ?_
        rintro i z m _ le ⟨⟨ok,sz⟩,g⟩
        obtain ⟨_,b,h⟩ := shiftAt ck cp ok g fun v => ih _ (by omega) v
        exact ⟨_,b,⟨Depth.cpAllowed ok,sz⟩,h⟩
      have af : ∃ u, (c.n+1)*u ≤ l ∧ FB (Val L c) c (t.up j) fb u := by
        cases o with
        | nil => exact ⟨0,by simp,.nil⟩
        | some ok g =>
          obtain ⟨_,b,h⟩ := shiftAt ck cp ok g fun v => ih _ (by omega) v
          exact ⟨_,b,.some (Depth.cpAllowed ok) h⟩
      obtain ⟨_,b,g⟩ := aux
      obtain ⟨_,a,p⟩ := af
      refine ⟨_,?_,V.pack (.obj k g p)⟩
      rw [Nat.mul_add,Nat.mul_add]; omega
    | @lam p q b ρ r t n k hp nd hc sh s allow =>
      have pay := Nat.mul_pos (show 0 < 1+t.w by omega) w
      have aux : ∃ u, (c.n+1)*u ≤ n ∧
          Slots L (Val L c) ρ (c.kid (t.up j)) (Depth.minusNames b.uses q) u := by
        refine s.transport _ ?_
        rintro i z m hz le (g|⟨name,y,he,sz,g⟩)
        · obtain ⟨_,b,h⟩ := shiftAt ck cp (allow z hz) g fun v => ih _ (by omega) v
          exact ⟨_,b,.inl h⟩
        · obtain ⟨_,b,h⟩ := shiftAt ck cp (allow z hz) g fun v => ih _ (by omega) v
          exact ⟨_,b,.inr ⟨_,_,he,sz,h⟩⟩
      obtain ⟨_,b,g⟩ := aux
      refine ⟨_,?_,V.pack (.lam k hp nd hc sh g fun z hz => Depth.cpAllowed (allow z hz))⟩
      rw [Nat.mul_add,Nat.mul_left_comm]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ fac) b
end Carry
