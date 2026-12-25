import Evaluator
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {B : Nat} {p : Port}

def refs (σ : Defs) : Local := fun z => .ref z (σ z)

/-- The two parsed programs have the same structure. Each synthetic
    outer let corresponds to one cached global. The universal quantifiers
    concern syntactic linking only, with *arbitrary* replacements. -/
inductive Same (L : Layout) : Bindings → E → Expr → Prop where
  | done : (∀ σ, Shape L (refs σ) .tm u (link σ x)) → Same L [] x u
  | more : (∀ σ, Shape L (refs σ) .tm rhs (link σ y)) →
      (L.prog i = code (.name z) b ∧ z.utf8ByteSize ≤ L.cap) → Same L ds x b →
      Same L ((z,y)::ds) x (.app j (.lam i (.name z) b) rhs)

variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
theorem noRef {z} (v : Val L c t x n) (h : x = .ref z y) : False := by
  cases v.view with
  | @obj _ _ _ fb => cases fb <;> cases h
  | @array _ xs => cases xs <;> cases h
  | _ => cases h

theorem saveSlots {u : Uses} {σ : Defs} {z}
    (sz : String.utf8ByteSize z ≤ L.cap) (ck : Depth.copiesOK c)
    (s : Slots L (Val L c) (refs σ) (c.kid f) (Depth.minusNames u (.name z)) m)
    (v : Val L c a x n)
    (ok : Depth.patOK c f ((Pattern.name z).bind u) (.one [a]) = true) :
    ∃ k, k ≤ m+n ∧ Slots L (Val L c) (refs (Native.save σ z x)) (c.kid f) u k := by
  have eq : selected [z] u = u.filter (fun p => p.1 == z) := by
    unfold selected; congr 1; funext a; apply Bool.eq_iff_iff.mpr; simp
  have use : Depth.UseOK c f a ((selected [z] u).map Prod.snd) := by
    rw [eq]; simpa [Depth.patOK,Pattern.bind,Depth.UseOK] using ok
  obtain ⟨j,l,g⟩ := distribute ck v use (fun _ => x) rfl
  obtain ⟨k,b,r⟩ := interleave
    (U:=fun u => Wrap L (Val L c) (c.kid f u.2) (refs (Native.save σ z x) u.1)) s g (by
      intro w _
      constructor
      · intro h i t
        simp [Pattern.names] at h
        simpa [refs,Native.save,Ne.symm h] using t
      · intro h i t
        simp at h
        rcases t with t|⟨_,_,e,_⟩
        · exact .inr ⟨z,x,by simp [refs,Native.save,h],sz,t⟩
        · exact False.elim (noRef v e))
  have all : u.filter (fun w => !([z].contains w.1) || [z].contains w.1) = u := by
    apply List.filter_eq_self.mpr; intro w _; cases [z].contains w.1 <;> rfl
  simp only [Pattern.names,all] at r
  exact ⟨_,by omega,r⟩
end Carry
