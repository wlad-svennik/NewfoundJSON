import Erase
namespace Clock
open Bridge
open Count (erase)
variable {x y : E}
theorem eraseProject {xs fb} {go : Next (table xs fb) x}
    {ng : Native.Next (table xs fb) x} (ih : pairN go ng) :
    erase (project xs fb x go) = Native.project xs fb x ng := by
  unfold project Native.project
  split
  · rename_i e
    split <;> rename_i f <;> rw [e] at f <;> cases f;rfl
  · rename_i e
    cases fb with
    | none => dsimp only;split <;> rename_i f <;> rw [e] at f <;> cases f;rfl
    | some q =>
      obtain ⟨p,b⟩ := q
      dsimp only
      split <;> rename_i he <;> split <;> rename_i f <;> rw [e] at f <;> cases f
      all_goals split <;> rename_i hf <;> rw [he] at hf <;> cases hf
      · rfl
      · rw [erase_bind,ih];rfl

theorem eraseCombine : erase (combine x y) = Native.combine x y := by
  unfold combine Native.combine
  cases Native.asTable x with
  | none => rfl
  | some a =>
    obtain ⟨⟨_,_⟩,_⟩ := a
    cases Native.asTable y with
    | none => rfl
    | some b => obtain ⟨⟨_,_⟩,_⟩ := b; rfl

theorem erasePrim {o} {go : Next (.fn o) x} {ng : Native.Next (.fn o) x} (ih : pairN go ng) :
    erase (primitive o x go) = Native.primitive o x ng := by
  unfold primitive
  split
  · exact eraseChoose ih
  · exact eraseLogic ih
  · exact eraseLogic ih
  · exact eraseCombine
  · rw [Native.primitive.eq_5];split <;> rfl
  · rw [Native.primitive.eq_6];split <;> rfl
  · rw [Native.primitive.eq_7];split <;> rfl
  · rw [Native.primitive.eq_8]
    · unfold dataPrimitive
      split
      · rw [Native.dataPrimitive.eq_1]
        unfold enumerateKeys Native.enumerateKeys
        cases Native.asTable x with
        | none => rfl
        | some a => obtain ⟨⟨_,_⟩,_⟩ := a; rfl
      · rw [Native.dataPrimitive.eq_2]
        unfold joinText Native.joinText
        split <;> rename_i h <;> split <;> rename_i h' <;> rw [h] at h' <;>
          cases h' <;> first | rfl | exact erase_add _ _
      · rw [Native.dataPrimitive.eq_3] <;> try assumption
        split
        · split <;> rename_i he <;> split <;> rename_i hf <;> rw [he] at hf <;> cases hf <;> rfl
        · rfl
    all_goals
      intros;subst_vars;first | contradiction | (exfalso; solve_by_elim [rfl,HEq.rfl])

theorem eraseFoldLoop {p b seed xs}
    {go : Next (.ap (.fn "Fold") (.lam p b)) (arr [seed,arr xs])}
    {ng : Native.Next (.ap (.fn "Fold") (.lam p b)) (arr [seed,arr xs])}
    (ih : pairN go ng) a rest h :
    erase (foldLoop go a rest h) = Native.foldLoop ng a rest h := by
  induction rest generalizing a with
  | nil => rfl
  | cons x ys it =>
    rw [foldLoop,Native.foldLoop,erase_bind,ih]
    congr 1; funext z; cases z
    dsimp only
    split <;> rename_i he <;> split <;> rename_i hf <;> rw [he] at hf <;> cases hf
    · rfl
    · rw [erase_bind,ih]
      congr 1; funext v; cases v
      exact it _ _

theorem eraseRunFold {g seed xs}
    {go : Next (.ap (.fn "Fold") g) (arr [seed,arr xs])}
    {ng : Native.Next (.ap (.fn "Fold") g) (arr [seed,arr xs])}
    (ih : pairN go ng) : erase (runFold g seed xs go) = Native.runFold g seed xs ng := by
  cases g <;> simp only [runFold,Native.runFold,erase_bind,ih] <;> try rfl
  congr 1; funext z; cases z
  exact eraseFoldLoop ih _ _ _

theorem eraseDispatch {go : Next x y} {ng : Native.Next x y} (ih : pairN go ng) :
    erase (dispatch x y go) = Native.dispatch x y ng := by
  unfold dispatch
  split
  · rw [Native.dispatch.eq_1]
    split <;> rename_i he <;> split <;> rename_i hf <;> rw [he] at hf <;> cases hf
    · rfl
    · rw [erase_bind,ih];rfl
  · exact erasePrim ih
  · rw [Native.dispatch.eq_3]
    rename_i g _
    cases Native.asArray y with
    | none => rfl
    | some a =>
      obtain ⟨xs,e⟩ := a
      subst y
      dsimp only
      rw [erase_bind,eraseItems (f:=E.ap g) (ng:=fun z h => ng _ (.item h))
           (fun _ h => ih _ (.item h))]
      rfl
  · rw [Native.dispatch.eq_4]
    cases Native.foldArgs y with
    | none => rfl
    | some a =>
      obtain ⟨⟨seed,xs⟩,e⟩ := a
      subst y
      exact eraseRunFold ih
  · rw [Native.dispatch.eq_5]
    rename_i g _
    cases Native.asArray y with
    | none => rfl
    | some a =>
      obtain ⟨xs,e⟩ := a
      subst y
      dsimp only
      rw [erase_bind,eraseItems (f:=E.ap g) (ng:=fun z h => ng _ (.test h))
           (fun _ h => ih _ (.test h))]
      congr 1
      funext z
      obtain ⟨bs,_⟩ := z
      dsimp only
      cases select xs bs with
      | none => rfl
      | some a => cases a; rfl
  · rw [Native.dispatch.eq_6]
    · cases Native.asTable x with
      | none => rfl
      | some a =>
        obtain ⟨⟨xs,fb⟩,e⟩ := a
        subst x
        exact eraseProject ih
    all_goals intros;subst_vars;first | contradiction | (exfalso; solve_by_elim [rfl,HEq.rfl])
end Clock
