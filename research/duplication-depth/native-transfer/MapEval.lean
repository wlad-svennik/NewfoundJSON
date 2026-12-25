import DataEval
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B : Nat} {p : Port} {g : T}
theorem mapTasks {xs i} (ck : Checks L.prog c) (ok : Depth.IterOK c f a)
    (mem : g ∈ c.kid f 0) (vg : Val L c g v n)
    (xs0 : Rows (Val L c) c a i xs m) (bound : i+xs.length ≤ a.w) :
    ∃ u, Depth.scale c a*u ≤ Depth.scale c a*(m+xs.length)+xs.length*n ∧
      Tasks L c (f.array a.w) (.ap v) i xs u := by
  induction xs0 with
  | nil => exact ⟨0,by simp,.nil⟩
  | @cons i x l xs m h _ ih =>
    simp only [List.length_cons] at bound
    obtain ⟨_,t,tx,vx⟩ := h
    obtain ⟨cp,allow,link⟩ := ok.2 _ mem _ (List.mem_range.mpr (by omega : i < a.w))
    obtain ⟨u,b,s⟩ := ih (by omega)
    have arg : ∃ j, Depth.scale c a * j ≤ n ∧ Val L c (a.cb g i) v j := by
      by_cases d : 1 < a.w
      · simpa only [Depth.scale,T.cb,if_pos d] using vg.copy ck.1 (cp d)
      · exact ⟨n,by simp [Depth.scale,d],by simpa [T.cb,d] using vg⟩
    obtain ⟨l',e',g'⟩ := arg
    have alk : ∀ z ∈ [a.cb g i], ∀ y ∈ [t], c.link z y (c.kid (f.array a.w) i) := by
      simpa using link t tx
    refine ⟨1+l'+l+u,?_,.cons ⟨allow,Work.app alk
      (.done ⟨_,.head _,g'⟩) (.done ⟨_,.head _,vx⟩)⟩ s⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.succ_mul xs.length] at b ⊢
    omega

theorem mapPay {xs} {go : Next (.ap (.fn "Map") v) (arr xs)}
    (ck : Checks L.prog c) (ih : NextOK L c B go)
    (ok : Depth.IterOK c f a) (mem : g ∈ c.kid f 0) (vg : Val L c g v n)
    (ha : Val L c a (arr xs) m) (le : W c f.h.length+n + m ≤ B) :
    paid L c (rate L B) (W c f.h.length+n+m) (8*(W c f.h.length+n+m))
        (dispatch _ _ go) (c.ret f a) := by
  obtain ⟨_,eq,nw,j,rfl,va⟩ := ha.arrInv
  obtain ⟨l,b,r⟩ := mapTasks ck ok mem vg va (by omega)
  have pos : 0 < Depth.scale c a := by unfold Depth.scale; split <;> omega
  have hi : xs.length ≤ Depth.scale c a := by unfold Depth.scale; split <;> omega
  have lo : l ≤ j+xs.length+n := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add _ (j+xs.length)]
    exact Nat.le_trans b (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
  have w := Depth.Wpos c a.h.length
  have cost : W c f.h.length+l ≤ W c f.h.length+n+(W c a.h.length+j) := by omega
  rw [dispatch.eq_3,recognise]
  dsimp only
  have z := itemsPay (go:=fun x h => go (.ap v x) (.item h)) (f:=E.ap v)
    (fun x h _ _ l k => (ih _ (.item h)).job l k) (by omega : l ≤ B) r
  apply weaken (m:=W c f.h.length+l) (i:=8*l) _ cost (by omega)
  refine over (n:=W c f.h.length) (post (q:=fun (v' : {w : E // Run .call _ w}) n =>
    ∃ ys, v'.val = arr ys ∧ ys.length = xs.length ∧ Rows (Val L c) c (f.array a.w) 0 ys n) z ?_) ?_
  · rintro ⟨_,_⟩ _ _ ⟨eq,h⟩;exact ret ⟨_,rfl,eq,h⟩
  · rintro v n _ ⟨ys,he,h',r⟩
    unfold Output; rw [he]
    exact ⟨_,ok.1,V.pack (.array rfl (eq.trans h'.symm) nw r)⟩

theorem projectPay {xs fb} {go : Next (table xs fb) x} {l r}
    (ck : Checks L.prog c) (ih : NextOK L c B go)
    (ok : Depth.TableOK c f a)
    (s : D L c f xs l) (h : FB (Val L c) c f fb r)
    (v : Val L c a x m) (le : l+r+m ≤ B) :
    paid L c (rate L B) (l+r+m) (8*(l+r+m)) (project _ _ _ go) (c.ret f a) := by
  unfold project
  split
  · rename_i y eq
    unfold keyLookup at eq; split at eq <;> try contradiction
    obtain ⟨_,u,lu,hk,g,mem,vy⟩ := s.all (find_mem eq)
    have z := ok _ (Depth.allowed_mem hk.1) _ mem
    rw [if_neg (L.pos _)] at z
    exact ⟨by simp [Sized],u,by omega, by simp only [List.length_nil,Nat.zero_add];exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _),g,z,vy⟩
  · rename_i no
    cases h with
    | nil => exact fail
    | @some p body _ i h =>
      dsimp only
      split
      · exact fail
      · rename_i bs eq
        obtain ⟨t,k,vt⟩ := h
        have z := ok _ (Depth.allowed_mem i) _ k
        rw [if_pos rfl] at z
        obtain ⟨j,b,q⟩ := beta ck z.1 vt v eq
        have step := (ih _ (.miss no eq)).job (by omega : j ≤ B) (widen q z.2)
        refine weaken (post step ?_) (by omega) (by omega)
        intro u k _ h;exact ret h

end Carry
