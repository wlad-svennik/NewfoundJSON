import AdditiveEval
namespace Carry.Linear
open Bridge Clock
variable {b n : Nat} {x y : E}

theorem projectT {xs fb} {go : Next (table xs fb) x} (ih : Calls go)
    (l : Base b) (s : OK b (table xs fb)) (a : OK b x) :
    Tracks b (project xs fb x go) Out := by
  obtain ⟨r,k⟩ := tab.mp s
  unfold project
  split
  · rename_i e
    unfold keyLookup at e;split at e
    · exact pureT (r _ (find_mem e)).2
    · contradiction
  · cases fb with
    | none => exact err
    | some q =>
      obtain ⟨p,t⟩ := q
      dsimp only
      split
      · exact err
      · rename_i e
        apply chain (ih _ _ l (beta (k p t rfl) a e))
        rintro _ ⟨_,_⟩ _ v;exact pureT v

theorem combineT (a : OK b (arr [x,y])) : Tracks b (combine x y) Out := by
  unfold combine
  cases Native.asTable x with
  | none => exact err
  | some u =>
    obtain ⟨⟨xs,f⟩,e⟩ := u
    cases Native.asTable y with
    | none => exact err
    | some v =>
      obtain ⟨⟨ys,g⟩,d⟩ := v
      change x = table xs f at e
      change y = table ys g at d
      subst x y
      simp only [array,List.forall_mem_cons] at a
      exact pureT (merged a.1 a.2.1 _)

theorem keysT (l : Base b) (a : OK b x) : Tracks b (enumerateKeys x) Out := by
  unfold enumerateKeys
  cases Native.asTable x with
  | none => exact err
  | some t =>
    obtain ⟨⟨xs,f⟩,hx⟩ := t
    change x = table xs f at hx
    subst x
    apply pureT
    apply array.mpr
    intro v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (mem_keyNames.mp hk)
    have h := ((tab.mp a).1 z hz).1
    have t : "str".utf8ByteSize ≤ b := Nat.le_trans (by decide : "str".utf8ByteSize ≤ 6)
      (Nat.le_trans (Nat.le_add_left ..) l)
    exact Nat.max_le.mpr ⟨t,h⟩

private theorem emit (n : Nat) : n ≤ gain (List.replicate n .nil) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [List.replicate_succ,gain_cons]; omega

theorem joinT (l : Base b) : Tracks b (joinText x) Out := by
  unfold joinText
  split
  · exact err
  · rename_i str _
    simp only [Count.add,Count.ok,Tracks,List.append_nil]
    refine ⟨?_,?_⟩
    · intro z h
      have e := (List.mem_replicate.mp h).2
      subst z; exact Nat.zero_le _
    · change max "str".utf8ByteSize str.utf8ByteSize ≤ b + gain (List.replicate str.utf8ByteSize .nil)
      have := emit str.utf8ByteSize
      have : "str".utf8ByteSize = 3 := by decide
      unfold Base at l
      omega

/-- Lazy boolean calls have no dispatch event. Only strict operations
    may spend the two extra bytes. -/
theorem primitiveT {o} {go : Next (.fn o) x} (ih : Calls go) (l : Base b)
    (s : OK b (.fn o)) (a : OK b x) (le : b ≤ n)
    (room : maths o ∨ o = "neg" → b+(2+increment (.ap (.fn o) x)) ≤ n) : Tracks n (primitive o x go) Out := by
  unfold primitive
  split
  · exact chooseT ih (Nat.le_trans l le) (a.lift le)
  · exact logicT ih (Nat.le_trans l le) (a.lift le)
  · exact logicT ih (Nat.le_trans l le) (a.lift le)
  · exact combineT (a.lift le)
  · split
    · exact pureT (ap.mpr ⟨s.lift le,a.lift le⟩)
    · exact err
  · split
    · exact pureT (ap.mpr ⟨s.lift le,a.lift le⟩)
    · exact err
  · split
    · exact pureT (ap.mpr ⟨s.lift le,a.lift le⟩)
    · exact err
  · unfold dataPrimitive
    split
    · exact keysT (Nat.le_trans l le) (a.lift le)
    · exact joinT (Nat.le_trans l le)
    · split
      · split
        · rename_i k v eq
          apply pureT
          change OK n (.lit k v)
          unfold Base at l
          by_cases m : ¬ (maths o ∨ o = "neg")
          · obtain ⟨i,j⟩ := scalarBound (b:=b-1) (by omega)
              ⟨fun h => (m (.inr h)).elim,fun _ _ _ h => (m (.inl h)).elim⟩ eq
            dsimp only at i j
            have := byteLe v
            unfold OK;rw [width];omega
          · exact (scalar (by omega) a eq).lift (room (Classical.byContradiction m))
        · exact err
      · exact err

theorem loopT {p t seed xs}
    {go : Next (.ap (.fn "Fold") (.lam p t)) (arr [seed,arr xs])} (ih : Calls go)
    {a rest h} (l : Base b) (s : OK b (.lam p t)) (v : OK b a)
    (r : ∀ z ∈ rest, OK b z) : Tracks b (foldLoop go a rest h) Out := by
  induction rest generalizing b a with
  | nil => exact pureT v
  | cons x ys it =>
    rw [foldLoop]
    apply chain (ih _ _ l (r _ (.head _)))
    rintro n ⟨y,hy⟩ le g
    dsimp only
    split
    · exact err
    · rename_i e
      have z : OK n (arr [a,y]) := by simp [v.lift le,show OK n y from g]
      apply chain (ih _ _ (Nat.le_trans l le) (beta (s.lift le) z e))
      rintro m ⟨w,hw⟩ ge q
      have t := Nat.le_trans le ge
      exact it (Nat.le_trans l t) (s.lift t) q (fun _ hz => (r _ (.tail _ hz)).lift t)

theorem folded {g seed xs} (s : OK b g) (v : OK b seed) (r : ∀ z ∈ xs, OK b z) :
    OK b (foldExpr g seed xs) := by
  induction xs generalizing seed with
  | nil => exact v
  | cons x xs it =>
    apply it _ (fun _ hz => r _ (.tail _ hz))
    simp [s,v,r _ (.head _)]

theorem foldT {g seed xs} {go : Next (.ap (.fn "Fold") g) (arr [seed,arr xs])}
    (ih : Calls go) (l : Base b) (s : OK b g) (a : OK b (arr [seed,arr xs])) :
    Tracks b (runFold g seed xs go) Out := by
  simp only [array,List.forall_mem_cons] at a
  unfold runFold
  split
  · apply chain (ih _ _ l a.1)
    rintro n ⟨_,_⟩ le v
    exact loopT ih (Nat.le_trans l le) (s.lift le) v (fun _ hz => (a.2.1 _ hz).lift le)
  · apply chain (ih _ _ l (folded s a.1 a.2.1))
    rintro _ ⟨_,_⟩ _ v;exact pureT v

theorem dispatchT {go : Next x y} (ih : Calls go) (l : Base b) (s : OK b x) (a : OK b y) :
    Tracks (b+(2+increment (.ap x y))) (dispatch x y go) Out := by
  have le : b ≤ b+(2+increment (.ap x y)) := Nat.le_add_right _ _
  have m := Nat.le_trans l le
  unfold dispatch
  split
  · split
    · exact err
    · rename_i e
      apply chain (ih _ _ m ((beta s a e).lift le))
      rintro _ ⟨_,_⟩ _ v;exact pureT v
  · exact primitiveT ih l s a le (fun _ => Nat.le_refl _)
  · rename_i g _
    cases Native.asArray y with
    | none => exact err
    | some u =>
      obtain ⟨xs,e⟩ := u;subst y
      dsimp only
      apply chain (itemsT (f:=E.ap g) (fun _ h => ih _ (.item h)) m
        (fun _ h => ap.mpr ⟨(ap.mp s).2.lift le, array.mp (a.lift le) _ h⟩))
      rintro _ ⟨_,_⟩ _ v;exact pureT (array.mpr v)
  · cases Native.foldArgs y with
    | none => exact err
    | some u =>
      obtain ⟨⟨seed,xs⟩,e⟩ := u;subst y
      exact foldT ih m ((ap.mp s).2.lift le) (a.lift le)
  · rename_i g _
    cases Native.asArray y with
    | none => exact err
    | some u =>
      obtain ⟨xs,e⟩ := u;subst y
      dsimp only
      apply chain (itemsT (f:=E.ap g) (fun _ h => ih _ (.test h)) m
        (fun _ h => ap.mpr ⟨(ap.mp s).2.lift le,array.mp (a.lift le) _ h⟩))
      rintro n ⟨bs,_⟩ ge _
      dsimp only
      cases select xs bs with
      | none => exact err
      | some w =>
        obtain ⟨ys,h⟩ := w
        exact pureT (array.mpr fun _ hz => (array.mp a _ (h.sublist.subset hz)).lift (Nat.le_trans le ge))
  · cases Native.asTable x with
    | none => exact err
    | some u =>
      obtain ⟨⟨xs,fb⟩,e⟩ := u;subst x
      exact projectT ih m (s.lift le) (a.lift le)
end Carry.Linear
