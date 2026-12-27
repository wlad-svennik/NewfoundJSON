/- Only source syntax and the input supply object field names. A string
   computed by Join can select a field but cannot introduce a new key.
   Counting the available names bounds every key enumeration even
   after repeated duplication and merging. -/
import Trace
import KeyMerge

namespace Hierarchy
open Bridge Phase

def labels : E → List String
  | .cell k x y => k.toList ++ labels x ++ labels y
  | .ap x y => labels x ++ labels y
  | .ref _ x | .obj x | .lam _ x => labels x
  | _ => []

def programLabels : Bindings → E → List String
  | [], t => labels t
  | (_,e)::ds, t => labels e ++ programLabels ds t

theorem labels_size (e : E) : (labels e).length ≤ sz e := by
  induction e <;> simp only [labels,sz,List.length_append,List.length_nil] <;> try omega
  case cell k x y l r => cases k <;> simp <;> omega

variable {ks : List String} {x y : E}

theorem labels_ok (h : labels x ⊆ ks) : KeyOK ks x := by
  induction x <;> try exact trivial
  case ref ih | lam ih | obj ih => exact ih h
  case ap l r =>
    rw [labels] at h
    exact ⟨l (List.Subset.trans (List.subset_append_left ..) h), r (List.Subset.trans (List.subset_append_right ..) h)⟩
  case cell k x y l r =>
    rw [labels] at h
    refine ⟨?_,l ?_,r (List.Subset.trans (List.subset_append_right ..) h)⟩
    · intro s e; subst k; apply h; simp
    · exact List.Subset.trans (List.subset_append_right ..) (List.Subset.trans (List.subset_append_left ..) h)

theorem key_link {σ : Defs} (d : ∀ n, KeyOK ks (σ n)) (s : KeyOK ks x) :
    KeyOK ks (link σ x) := by
  induction x <;> simp only [link,KeyOK] at *
  case g n => exact d n
  case ref i | lam i | obj i => exact i s
  case cell l r => exact ⟨s.1,l s.2.1,r s.2.2⟩
  case ap l r => exact ⟨l s.1,r s.2⟩
  all_goals trivial

private def KeyDict (ks : List String) (d : Dict) := ∀ n v, d n = some v → KeyOK ks v

private theorem key_bind {p bs} (m : bindArgs p x = some bs) (s : KeyOK ks x) :
    KeyDict ks (dict bs) := by
  induction p generalizing x bs with
  | lo n | hi n =>
    rw [bindArgs] at m
    split at m <;> try contradiction
    cases m
    intro y v h
    simp [dict] at h
    exact h.2 ▸ s
  | nil =>
    cases x <;> simp [bindArgs] at m
    subst bs
    intro y v h; cases h
  | cons p q ip iq =>
    cases x <;> try cases m
    case cell k a b =>
      cases k <;> try cases m
      simp only [bindArgs,bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at m
      obtain ⟨xs,u,_,v,rfl⟩ := m
      intro y t h
      rw [dict_append] at h
      cases e : dict xs y with
      | none => rw [e] at h; exact iq v s.2.2 y t h
      | some w => rw [e] at h; cases h; exact ip u s.2.1 y _ e

private theorem key_replace {d : Dict} (s : KeyOK ks x) (h : KeyDict ks d) :
    KeyOK ks (replace d x) := by
  induction x generalizing d <;> simp only [replace,KeyOK] at *
  case v n =>
    cases e : d n with
    | none => trivial
    | some v => exact h n _ e
  case lam i =>
    refine i s ?_
    intro n v e
    unfold hide at e
    split at e
    · contradiction
    · exact h n v e
  case obj i | ref i => exact i s h
  case cell l r => exact ⟨s.1,l s.2.1 h,r s.2.2 h⟩
  case ap l r => exact ⟨l s.1 h,r s.2 h⟩
  all_goals trivial

private theorem key_fold {f a xs} (u : KeyOK ks f) (v : KeyOK ks a)
    (h : KeyOK ks (arr xs)) : KeyOK ks (foldExpr f a xs) := by
  induction xs generalizing a with
  | nil => exact v
  | cons x xs ih =>
    apply ih _ h.2.2
    simp only [arr,List.foldr_cons,List.foldr_nil,KeyOK]
    exact ⟨u,by simp,v,by simp,h.2.1,trivial⟩

private theorem key_map {f xs} (u : KeyOK ks f) (h : KeyOK ks (arr xs)) :
    KeyOK ks (arr (xs.map (E.ap f))) := by
  induction xs with
  | nil => exact h
  | cons _ _ i => exact ⟨h.1,⟨u,h.2.1⟩,i h.2.2⟩

private theorem key_sublist {xs ys : List E} (l : ys.Sublist xs) (h : KeyOK ks (arr xs)) :
    KeyOK ks (arr ys) := by
  induction l with
  | slnil => exact h
  | cons _ _ i => exact i h.2.2
  | cons₂ _ _ i => exact ⟨h.1,h.2.1,i h.2.2⟩

private theorem distinct_le {xs : List String} (d : xs.Nodup) (h : xs ⊆ ks) :
    xs.length ≤ ks.length := by
  induction xs generalizing ks with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp d
    have u := h (List.Mem.head _)
    have l : xs ⊆ ks.erase x := by
      intro z hz
      exact (List.mem_erase_of_ne (show z ≠ x from fun e => p (e ▸ hz))).mpr (h (.tail _ hz))
    have t := ih q l
    rw [List.length_erase_of_mem u] at t
    have : 0 < ks.length := List.length_pos_of_mem u
    rw [List.length_cons];omega

private theorem enum_bound {xs f} (h : KeyOK ks (table xs f)) :
    (keyNames xs).length ≤ ks.length := by
  apply distinct_le (keyNames_nodup _)
  intro s hs
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp ((keyNames_sublist _).subset hs)
  exact (key_fields h z m).1

private theorem enum_ok (xs : Fields) : KeyOK ks (keyArray xs) := by
  unfold keyArray
  induction keyNames xs with
  | nil => trivial
  | cons _ _ ih => exact ⟨by simp,trivial,ih⟩

/-- Preserve the same trace, result and event count. The restriction
    on enumerations follows from the label set before evaluation. -/
theorem limit_trace {m p e v w} (r : T p e v w) (s : KeyOK ks e) (l : ks.length ≤ m) :
    KeyOK ks v ∧ Limited m p e v w := by
  induction r with
  | literal => exact ⟨s,.literal⟩
  | builtin => exact ⟨s,.builtin⟩
  | lambda => exact ⟨s,.lambda⟩
  | nil => exact ⟨s,.nil⟩
  | global _ i => exact ⟨(i s).1,.global (i s).2⟩
  | cell _ _ i j =>
    obtain ⟨a,b⟩ := i s.2.1
    obtain ⟨c,d⟩ := j s.2.2
    exact ⟨⟨s.1,a,c⟩,.cell b d⟩
  | object _ i => exact ⟨(i s).1,.object (i s).2⟩
  | strict _ _ _ i j k =>
    obtain ⟨a,b⟩ := i s.1
    obtain ⟨c,d⟩ := j s.2
    obtain ⟨p,q⟩ := k ⟨a,c⟩
    exact ⟨p,.strict b d q⟩
  | lazy u _ _ i j =>
    obtain ⟨a,b⟩ := i s.1
    obtain ⟨c,d⟩ := j ⟨a,s.2⟩
    exact ⟨c,.lazy u b d⟩
  | beta b _ i =>
    obtain ⟨a,t⟩ := i (key_replace s.1 (key_bind b s.2))
    exact ⟨a,.beta b t⟩
  | lookup h =>
    exact ⟨(key_fields (f:=none) s.1 _ (find_mem h)).2,.lookup h⟩
  | @lookupF key xs v p b h =>
    exact ⟨(key_fields (f:=some (p,b)) s.1 _ (find_mem h)).2,.lookupF h⟩
  | fallback h b _ i =>
    obtain ⟨a,t⟩ := i (key_replace s.1.2.2 (key_bind b s.2))
    exact ⟨a,.fallback h b t⟩
  | branchT _ _ i j =>
    obtain ⟨a,b⟩ := j s.2.2.2.2.1
    exact ⟨a,.branchT (i s.2.2.1).2 b⟩
  | branchF _ _ i j =>
    obtain ⟨a,b⟩ := j s.2.2.2.2.2.2.1
    exact ⟨a,.branchF (i s.2.2.1).2 b⟩
  | scalar h u => exact ⟨trivial,.scalar h u⟩
  | short h u _ i => exact ⟨trivial,.short h u (i s.2.2.1).2⟩
  | both h u _ _ i j => exact ⟨trivial,.both h u (i s.2.2.1).2 (j s.2.2.2.2.1).2⟩
  | partialFold h => exact ⟨s,.partialFold h⟩
  | partialMap h => exact ⟨s,.partialMap h⟩
  | partialFilter h => exact ⟨s,.partialFilter h⟩
  | fold _ i =>
    obtain ⟨a,t⟩ := i (key_fold s.1.2 s.2.2.1 s.2.2.2.2.1)
    exact ⟨a,.fold t⟩
  | filter _ h i =>
    exact ⟨key_sublist h.sublist s.2,.filter (i (key_map s.1.2 s.2)).2 h⟩
  | map _ i =>
    obtain ⟨a,t⟩ := i (key_map s.1.2 s.2)
    exact ⟨a,.map t⟩
  | merge => exact ⟨key_merge s.2.2.1 s.2.2.2.2.1,.merge⟩
  | keys _ => exact ⟨enum_ok _,.keys (Nat.le_trans (enum_bound s.2) l)⟩
  | join h => exact ⟨trivial,.join h⟩

end Hierarchy
