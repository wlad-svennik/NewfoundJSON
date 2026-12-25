import MapEval
namespace Carry
open Clock
open Bridge
open Depth (T K C W Checks)
variable {L : Layout} {c : C} {t f a g : T} {v : E} {m n w B : Nat}

/-- An iteration reserves its callback, pair, item and one unit for the
    loop. The accumulator is passed separately, at its current weight. -/
def FoldTask (L : Layout) (c : C) (f a g t : T) (v : E) (i : Nat) (x : E) (charge : Nat) : Prop :=
  ∃ k l, charge = 1+k+W c (t.args f i).h.length+l ∧
    Val L c (t.cb g i) v k ∧ At (Val L c) (c.kid t i) x l ∧ Depth.TurnOK c f a g t i

theorem foldTasks {xs i} (ck : Checks L.prog c)
    (ok : ∀ i ∈ List.range t.w, Depth.TurnOK c f a g t i)
    (vg : Val L c g v n) (src : Rows (Val L c) c t i xs m) (bound : i+xs.length ≤ t.w) :
    ∃ u, Depth.scale c t*u ≤ Depth.scale c t*(m+xs.length)+xs.length*(n+W c f.h.length) ∧
      Seq (FoldTask L c f a g t v) i xs u := by
  induction src with
  | nil => exact ⟨0,by simp,.nil⟩
  | @cons i x l xs m h _ ih =>
    simp only [List.length_cons] at bound
    have e := ok i (List.mem_range.mpr (by omega))
    obtain ⟨u,b,s⟩ := ih (by omega)
    have cb : ∃ k, Depth.scale c t * k ≤ n ∧ Val L c (t.cb g i) v k := by
      by_cases d : 1 < t.w
      · simpa only [Depth.scale,T.cb,if_pos d] using vg.copy ck.1 (e.1 d).2
      · exact ⟨n,by simp [Depth.scale,d],by simpa [T.cb,d] using vg⟩
    obtain ⟨k,bk,g'⟩ := cb
    have price : Depth.scale c t * W c (t.args f i).h.length ≤ W c f.h.length := by
      by_cases d : 1 < t.w
      · simp only [Depth.scale,T.args,T.array,T.cb,if_pos d,T.up_len]
        exact Depth.factor (ck.1 _ (e.1 d).1).1
      · simp [Depth.scale,T.args,T.cb,T.array,d]
    refine ⟨1+k+W c (t.args f i).h.length+l+u,?_,.cons ⟨k,l,rfl,g',h.2,e⟩ s⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.succ_mul xs.length] at b ⊢
    omega

theorem foldLoopPay {p b seed xs i rest acc}
    {go : Next (.ap (.fn "Fold") (.lam p b)) (arr [seed,arr xs])}
    (ck : Checks L.prog c) (ih : NextOK L c B go)
    (two : 2 ≤ c.n) (tasks : Seq (FoldTask L c f a g t (.lam p b)) i rest m)
    (h : Bridge.Prefix (.lam p b) seed xs acc rest)
    (av : At (Val L c) (c.ret f a) acc w) (le : w+m ≤ B) :
    paid L c (rate L B) (w+m) (8*m) (foldLoop go acc rest h) (c.ret f a) := by
  induction tasks generalizing acc w with
  | nil => rw [foldLoop];exact Carry.ok av
  | @cons i x j ys m task _ rec =>
    obtain ⟨k,l,rfl,vg,vx,_,k0,k1,back,item,link⟩ := task
    rw [foldLoop]
    let z := W c (t.args f i).h.length
    apply weaken (m:=l+(w+k+z+1+m)) (i:=8*l-2+8*m) _ (by dsimp [z];omega) (by omega)
    apply bindPay ((ih x (.foldItem h)).val (by omega) vx)
    rintro ⟨y,rx⟩ u lu ⟨s,mem,vy⟩
    dsimp only
    split
    · exact fail
    · rename_i bs eq
      obtain ⟨r,mr,vr⟩ := av
      have pair : Val L c (t.args f i) (arr [acc,y]) (z+(w+(u+0))) :=
        V.pack (.array rfl rfl two (.cons ⟨k0,r,back _ mr,vr⟩ (.cons ⟨k1,s,item _ mem,vy⟩ .nil)))
      obtain ⟨q,bq,job⟩ := beta ck link.1 vg pair eq
      have qb : q ≤ B := by dsimp [z] at *;omega
      have body := (ih _ (.foldBody h rx eq)).job qb (widen job link.2)
      apply weaken (m:=q+m+1) (i:=8*m) _ (by omega) (Nat.le_refl _)
      have spare := margin L B
      apply glue body (by omega) (by simp only [Nat.mul_add,Nat.mul_one];omega)
      rintro ⟨v,rv⟩ d ld out
      exact ⟨d+m,8*m,by omega,by simp only [Nat.mul_add,Nat.mul_one];omega,
        rec (h.more rx eq rv) out (by omega)⟩

theorem Val.lamInv (h : Val L c g v n) (k : g.k = K.lam) : ∃ p b, v = .lam p b := by
  cases h.view with
  | lam => exact ⟨_,_,rfl⟩
  | prim _ e => rw [k] at e;unfold cat at e;repeat first | contradiction | split at e
  | _ => simp_all

theorem foldPay {seed xs} {go : Next (.ap (.fn "Fold") v) (arr [seed,arr xs])}
    (ck : Checks L.prog c) (ih : NextOK L c B go)
    (ok : a.k = K.arr → a.w = 2 → Depth.FoldOK c f a)
    (mem : g ∈ c.kid f 0) (vg : Val L c g v n)
    (ha : Val L c a (arr [seed,arr xs]) m) (le : W c f.h.length+n+m ≤ B) :
    paid L c (rate L B) (W c f.h.length+n+m) (8*(W c f.h.length+n+m))
        (dispatch _ _ go) (c.ret f a) := by
  obtain ⟨ka,wa,two,_,rfl,rows⟩ := ha.arrInv
  specialize ok ka wa
  rw [wa] at two
  obtain ⟨p,b,rfl⟩ := vg.lamInv (ok.2 _ mem).1
  cases rows with | @cons _ _ l _ _ vh tail =>
  cases tail with | cons items tail =>
  cases tail
  obtain ⟨_,t,mt,va⟩ := items
  obtain ⟨kt,eq,nw,j,rfl,src⟩ := va.arrInv
  obtain ⟨fuel,bound,tasks⟩ := foldTasks ck ((ok.2 _ mem).2 _ mt kt).2 vg src (by omega)
  have pos : 0 < Depth.scale c t := by unfold Depth.scale;split <;> omega
  have hi : xs.length ≤ Depth.scale c t := by unfold Depth.scale;split <;> omega
  have lo : fuel ≤ j+xs.length+(n+W c f.h.length) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add _ (j+xs.length)]
    exact Nat.le_trans bound (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
  have := Depth.Wpos c t.h.length
  obtain ⟨r,mr,vr⟩ := vh.2
  have seedVal : At (Val L c) (c.ret f a) seed l := ⟨r,ok.1 _ mr,vr⟩
  have recg : Native.foldArgs (arr [seed,arr xs]) = some ⟨(seed,xs),rfl⟩ := by
    change Native.foldArgs (.cell none seed (.cell none (arr xs) .nil)) = _
    rw [Native.foldArgs.eq_1]
    rw [recognise];rfl
  rw [dispatch.eq_4,recg];dsimp only;rw [runFold]
  apply weaken (m:=l+fuel) (i:=8*l-2+8*fuel) _ (by omega) (by omega)
  apply bindPay ((ih seed .foldSeed).val (by omega) seedVal)
  rintro ⟨acc,h⟩ w lw av
  exact foldLoopPay ck ih two tasks ⟨seed,rfl,h⟩ av (by omega)

#print axioms foldPay
end Carry
