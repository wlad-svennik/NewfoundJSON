import Compile
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
theorem untouched {bs : Bindings} {x} (no : x ∉ bs.map Prod.fst) :
    dict bs x = none := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at no
    simp only [dict,if_neg no.1]; exact ih no.2

theorem assemble {p q b ρ m n bs} (hp : Patt p q)
    (s : Slots L (Val L c) ρ (c.kid f) (Depth.minusNames b q) m)
    (hb : Budget L c f b p bs n)
    (eq : bs.map Prod.fst = names p) :
    let σ := assigned (dict bs) (shadow (names p) ρ)
    Sub (shadow (names p) ρ) σ (dict bs) b ∧
    ∃ k, k ≤ m+n ∧ Slots L (Val L c) σ (c.kid f) b k := by
  let σ := assigned (dict bs) (shadow (names p) ρ)
  have outside : ∀ x, x ∉ names p → σ x = ρ x := by
    intro z h; simp [σ,assigned,shadow,untouched (bs:=bs) (x:=z) (by rwa [eq]),h]
  constructor
  · intro z j hj a ha
    by_cases hz : z ∈ names p
    · simp [shadow,hz,replace,ha _ rfl,assigned]
    · obtain ⟨_,_,_,hv⟩ := s.all (x := (z,j)) (by simp [Depth.minusNames,← patNames hp,hj,hz])
      change Wrap L _ _ (ρ z) _ at hv
      change _ = σ z
      rw [outside z hz,shadow,if_neg hz]
      rcases hv with ⟨_,_,v⟩|⟨name,y,he,_,_,_,v⟩
      · exact v.stable a
      · rw [he]; exact congrArg (E.ref name) (v.stable a)
  · obtain ⟨w,l,g⟩ := hb σ (by intro z _ v e; simp [σ,assigned,e])
    obtain ⟨k,le,r⟩ := interleave (U:=fun z => Wrap L (Val L c) (c.kid f z.2) (σ z.1))
      s g (by
        intro z _
        refine ⟨?_,fun _ _ => id⟩
        intro h u v
        simp [← patNames hp] at h
        rw [outside _ h]; exact v)
    have a : b.filter (fun z => !(q.names.contains z.1) || (names p).contains z.1) = b := by
      apply List.filter_eq_self.mpr; intro z _; rw [patNames hp]; cases q.names.contains z.1 <;> rfl
    rw [a] at r
    exact ⟨k,by omega,r⟩

theorem beta {p r bs} (ck : Checks L.prog c) (dem : (f,a) ∈ c.calls)
    (hf : Val L c f (.lam p r) m) (ha : Val L c a x n)
    (h : bindArgs p x = some bs) :
    ∃ k, k ≤ m+n ∧ Job L c (c.ret f a) (replace (dict bs) r) k := by

  have h0 := Depth.checked ck dem
  generalize e : E.lam p r = z at hf
  cases hf.view with
  | array => rename_i xs _ _ _ _ _; cases xs <;> cases e
  | obj => rename_i fb _ _ _ _; cases fb <;> cases e
  | @lam p' q b ρ r' t w hk hp nd hc sh s _ =>
    cases e
    simp only [Depth.audit,hk,hc.1,decide_eq_true_eq] at h0
    obtain ⟨sz,po,body,sub⟩ := h0
    have bud := bind_budget (u:=b.uses) ck.1 hp nd po ha h
    obtain ⟨eq,_,_⟩ := binding h nilEnv
    obtain ⟨hs,k,le,sg⟩ := assemble hp s bud eq
    have sb := sh.sub hs
    obtain ⟨j,l,g⟩ := compile (t:=f) (p:=c.res b.site f.h) (γ:=some f) (h:=f.h) sb sg body
    change b.skeleton.units ≤ f.w at sz
    have m := Nat.mul_le_mul_right (W c f.h.length) (Nat.le_trans sz (Nat.le_add_left _ 1))
    exact ⟨_,by omega,widen g sub⟩
  | _ => cases e
end Carry
