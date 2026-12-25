import Args
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
theorem arr_inj {xs ys} (h : arr xs = arr ys) : xs = ys := by
  induction xs generalizing ys <;> cases ys <;> simp [arr] at h ⊢
  exact ⟨h.1,by apply_assumption;exact h.2⟩
theorem arr_no {u p b xs} : arr xs ≠ .cell none (.obj u) (.lam p b) := by
  cases xs with
  | nil => intro h;cases h
  | cons x xs => cases xs <;> intro h <;> cases h

theorem Val.arrInv {xs} (h : Val L c t (arr xs) m) :
    t.k = K.arr ∧ t.w = xs.length ∧ t.w ≤ c.n ∧
      ∃ n, m = W c t.h.length+n ∧ Rows (Val L c) c t 0 xs n := by
  generalize he : arr xs = x at h
  cases h.view with
  | array k l g v => rw [arr_inj he]; exact ⟨k,l,g,_,rfl,v⟩
  | @obj t ys m fb => cases fb <;> first | exact False.elim (arr_no he) | cases xs <;> cases he
  | _ => cases xs <;> cases he

theorem spine_arr {p i k ps x bs} (s : Spine p i k ps) (h : bindArgs p x = some bs) :
    ∃ xs, x = arr xs ∧ xs.length = k := by
  induction s using Spine.rec (motive_1:=fun _ _ _ => True) generalizing x bs with
  | hi | lo | tuple => trivial
  | nil => cases x <;> first | exact ⟨[],rfl,rfl⟩ | cases h
  | cons _ _ _ ih =>
    cases x <;> try simp only [bindArgs,reduceCtorEq] at h
    rename_i key a b
    cases key <;> simp only [bindArgs,bind,Option.bind,reduceCtorEq] at h
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i bs' eq
    obtain ⟨xs,rfl,rfl⟩ := ih eq
    exact ⟨a::xs,rfl,rfl⟩

theorem narrowPat {r z} (ok : Depth.patOK c f r (.one z) = true) (h : t ∈ z) :
    Depth.patOK c f r (.one [t]) = true := by
  cases r <;> simp only [Depth.patOK,decide_eq_true_eq,List.all_eq_true] at * <;> try contradiction
  all_goals intro v hv; rw [List.mem_singleton.mp hv]; exact ok t h
theorem bind_budget {p q bs u} (ck : Depth.copiesOK c)
    (pat : Patt p q) (nd : (names p).Nodup)
    (ok : Depth.patOK c f (q.bind u) (.one [t]) = true)
    (h : Val L c t x m) (b : bindArgs p x = some bs) : Budget L c f u p bs m := by
  induction pat using Patt.rec (motive_2 := fun p i _ ps _ =>
    ∀ {t xs m bs}, (names p).Nodup → Depth.patOK c f (ps.bind u) (.row t) = true →
      Rows (Val L c) c t i xs m → bindArgs p (arr xs) = some bs → Budget L c f u p bs m)
      generalizing t x m bs with
  | @hi z | @lo z =>
    simp only [bindArgs] at b
    split at b <;> try contradiction
    cases b
    intro ρ ha
    apply distribute (u:=u) (z:=z) ck h _ ρ (ha z (.head _) x (by simp [dict]))
    have eq : selected [z] u = u.filter (fun p => p.1 == z) := by
      unfold selected; congr 1; funext a; apply Bool.eq_iff_iff.mpr; simp
    rw [eq]; simpa [Depth.patOK,Pattern.bind,Depth.UseOK] using ok
  | tuple s ih =>
    obtain ⟨xs,rfl,l⟩ := spine_arr s b
    obtain ⟨k,g,_,w,rfl,r⟩ := h.arrInv
    simp only [Depth.patOK,Pattern.bind,List.all_cons,List.all_nil,k,g,l,if_true,
      and_self,Bool.and_true] at ok
    intro ρ he
    obtain ⟨_,a,k⟩ := ih nd ok r b ρ he
    exact ⟨_,by omega,k⟩
  | nil =>
    rename_i i t xs m bs h1 h2 h b
    cases h <;> try contradiction
    intro ρ _
    have ee : selected [] u = [] := by induction u <;> simp [selected] at * <;> assumption
    rw [names,ee];exact ⟨0,by omega,.nil⟩
  | @cons p1 q1 p2 i n q2 hp hq ia ib =>
    rename_i t xs m bs nd ok r b
    cases xs with
    | nil => cases b
    | cons z zs =>
      cases r with
      | cons g r =>
        obtain ⟨_,k,hk,v⟩ := g
        obtain ⟨ok1,ok2⟩ := Bool.and_eq_true_iff.mp ok
        change (do let xs ← bindArgs p1 z; let ys ← bindArgs p2 (arr zs); return xs ++ ys : Option Bindings) = some bs at b
        simp only [bind,Option.bind,pure] at b
        split at b <;> try contradiction
        rename_i u1 b1
        dsimp only at b
        split at b <;> try contradiction
        rename_i u2 b2
        cases b
        rw [names] at nd
        have left := ia (t:=k) ((List.pairwise_append.mp nd).1) (by
          exact narrowPat ok1 hk) v b1
        exact budgetJoin nd left (ib ((List.pairwise_append.mp nd).2.1) ok2 r b2) (binding b1 nilEnv).1
end Carry
