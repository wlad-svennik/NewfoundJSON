import MapEval
namespace Carry
open Clock
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
variable {B : Nat} {p : Port}
theorem jobArr {xs} (h : Job L c p (arr xs) m) :
    ∃ a ∈ p, a.k = K.arr ∧ a.w = xs.length ∧ ∃ n, m = W c a.h.length+n ∧ Tasks L c a id 0 xs n := by
  generalize he : arr xs = z at h
  cases h with
  | done v =>
    rw [←he] at v
    obtain ⟨_,k,v⟩ := v
    obtain ⟨hk,l,_,_,eq,r⟩ := v.arrInv
    exact ⟨_,k,hk,l,_,eq,r.mono fun _ _ _ h => ⟨h.1,.done h.2⟩⟩
  | array k hk _ r =>
    obtain ⟨l,s⟩ := rowTasks r
    rw [arr_inj he];rw [List.length_range] at l
    exact ⟨_,k,hk,l,_,rfl,s⟩
  | @obj _ _ fb => cases fb <;> first | exact False.elim (arr_no he) | cases xs <;> cases he
  | _ => cases xs <;> cases he

theorem boolPay {r : Result x} {i} (h : paid L c B m i r p) :
    Pay L B m i (readBool r) (fun _ j => j = 0) := by
  unfold readBool
  apply post h
  intro x u _ _
  split
  · exact weaken (m:=0) (ret rfl) (Nat.zero_le _) (Nat.le_refl _)
  · exact weaken (m:=0) (ret rfl) (Nat.zero_le _) (Nat.le_refl _)
  · exact fail

theorem choosePay {z} {go : Next (.fn "If") (arr [x,y,z])}
    (ih : NextOK L c B go) (l : C.sub (c.kid a 1) p) (r : C.sub (c.kid a 2) p)
    (le : m ≤ B) (s : Tasks L c a id 0 [x,y,z] m) :
    paid L c (rate L B) m (8*m) (choose x y z go) p := by
  cases s with | @cons _ _ i _ j g s =>
  cases s with | @cons _ _ j _ _ u s =>
  cases s with | @cons _ _ k _ _ v s =>
  cases s
  unfold choose
  apply weaken (i:=8*i-1+8*(j+k)) _ (Nat.le_refl _) (by omega)
  apply bindPay (boolPay ((ih _ (.branch (by simp) (.head _))).job (by omega) g.2))
  rintro ⟨b,h⟩ _ _ rfl
  cases b
  · refine weaken (post ((ih _ (.branch (by simp) (.tail _ (.tail _ (.head _))))).job
      (by omega) (widen v.2 r)) ?_) (by omega) (by omega)
    rintro ⟨_,_⟩ _ _ k;exact ret k
  · refine weaken (post ((ih _ (.branch (by simp) (.tail _ (.head _)))).job
      (by omega) (widen u.2 l)) ?_) (by omega) (by omega)
    rintro ⟨_,_⟩ _ _ k;exact ret k

theorem literal {k s j mark} (h : Depth.scalar w mark ∈ p) (pos : 0 < j) (sz : mark = 0 → Small (chunk L*j) (k,s)) :
    At (Val L c) p (.lit k s) (W c w*j) := by
  have a : mark = 0 → k.utf8ByteSize ≤ 5 := fun l => (sz l).1
  have := floorChunk L
  exact ⟨_,h,by simpa only [Depth.scalar_len] using (V.pack (L:=L) (c:=c)
    (.lit (k:=k) (s:=s) (t:=Depth.scalar w mark) rfl pos (fun l => Nat.le_trans (a l) (by omega)) (fun l => (sz l).2)))⟩

theorem testResult {k s op a} (h : Depth.fresh w ∈ p) (_b : Builtin op)
    (_e : scalarEval op a = .ok (k,s)) :
    At (Val L c) p (.lit k s) (W c w) := by
  simpa only [Nat.mul_one] using literal (L:=L) (c:=c) (k:=k) (s:=s) (j:=1)
    (mark:=1) h (by decide) (by simp)

theorem logicPay {o} {go : Next (.fn o) (arr [x,y])}
    (hop : o ∈ ["And","Or"]) (ih : NextOK L c B go)
    (k : Depth.fresh w ∈ p) (le : m ≤ B) (s : Tasks L c a id 0 [x,y] m) :
    paid L c (rate L B) (W c w+m) (8*m) (logic o hop x y go) p := by
  cases s with | @cons _ _ i _ j g s =>
  cases s with | @cons _ _ j _ _ u s =>
  cases s
  unfold logic
  refine over (p:=fun z n => (∃ b, z.val = boolLit b) ∧ n = 0) ?_ ?_
  · apply weaken (i:=8*i-1+8*j) _ (Nat.le_refl _) (by omega)
    apply bindPay (boolPay ((ih _ (.branch (.tail _ hop) (.head _))).job (by omega) g.2))
    rintro ⟨b,h⟩ _ _ rfl
    dsimp only
    split
    · exact weaken (m:=0) (ret ⟨⟨_,rfl⟩,rfl⟩) (Nat.zero_le _) (Nat.le_refl _)
    · refine weaken (post (boolPay ((ih _ (.branch (.tail _ hop) (.tail _ (.head _)))).job
        (by omega) u.2)) ?_) (by omega) (by omega)
      rintro ⟨_,_⟩ _ _ rfl;exact ret ⟨⟨_,rfl⟩,rfl⟩
  · rintro z _ _ ⟨⟨b,eq⟩,rfl⟩
    unfold Output;rw [eq,Nat.add_zero,← Nat.mul_one (W c w)]
    have := floorChunk L
    cases b
    · exact literal k (by decide) (fun _ => by rw [Nat.mul_one];exact boolean (b:=chunk L) (by omega) false)
    · exact literal k (by decide) (fun _ => by rw [Nat.mul_one];exact boolean (b:=chunk L) (by omega) true)

set_option maxHeartbeats 650000 in
theorem lazyPay {o} {go : Next (.fn o) x} {q}
    (ck : Checks L.prog c) (ih : NextOK L c B go)
    (hop : o ∈ ["If","And","Or"]) (hk : f.k = cat o)
    (link : ∀ a ∈ q, c.link f a p)
    (le : m ≤ B) (v : Job L c q x m) (ax : ∃ xs, x = arr xs) :
    paid L c (rate L B) (W c f.h.length+m) (8*(W c f.h.length+m)) (primitive o x go) p := by
  unfold primitive
  split
  · obtain ⟨a,k,t,l,_,rfl,r⟩ := jobArr (xs:=[_,_,_]) v
    have ok := Depth.checked ck (link a k).1
    change f.k = K.cond at hk
    simp only [Depth.audit,hk,decide_eq_true_eq] at ok
    exact weaken (narrow (choosePay ih (ok t l).1 (ok t l).2 (by omega) r) (link a k).2)
      (by omega) (by omega)
  · obtain ⟨a,k,_,_,_,rfl,r⟩ := jobArr (xs:=[_,_]) v
    have ok := Depth.checked ck (link a k).1
    change f.k = K.test at hk
    simp only [Depth.audit,hk,decide_eq_true_eq] at ok
    exact weaken (logicPay (by simp) ih ((link a k).2 _ ok) (by omega) r) (by omega) (by omega)
  · obtain ⟨a,k,_,_,_,rfl,r⟩ := jobArr (xs:=[_,_]) v
    have ok := Depth.checked ck (link a k).1
    change f.k = K.test at hk
    simp only [Depth.audit,hk,decide_eq_true_eq] at ok
    exact weaken (logicPay (by simp) ih ((link a k).2 _ ok) (by omega) r) (by omega) (by omega)
  · exact ((by decide : "Merge" ∉ ["If","And","Or"]) hop).elim
  · exact ((by decide : "Map" ∉ ["If","And","Or"]) hop).elim
  · exact ((by decide : "Fold" ∉ ["If","And","Or"]) hop).elim
  · exact ((by decide : "Filter" ∉ ["If","And","Or"]) hop).elim
  · unfold dataPrimitive
    split
    · exact ((by decide : "Keys" ∉ ["If","And","Or"]) hop).elim
    · exact ((by decide : "Join" ∉ ["If","And","Or"]) hop).elim
    · split
      · rename_i tag
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
        rcases hop with rfl|rfl|rfl <;> try contradiction
        all_goals
          split
          · rename_i eq
            obtain ⟨xs,rfl⟩ := ax
            obtain ⟨a,k,_⟩ := jobArr v
            have ok := Depth.checked ck (link a k).1
            change f.k = K.test at hk
            simp only [Depth.audit,hk,decide_eq_true_eq] at ok
            exact weaken (Carry.ok (testResult ((link a k).2 _ ok) (by simp [Builtin]) eq)) (by omega) (Nat.le_refl _)
          · exact fail
      · exact fail
end Carry
