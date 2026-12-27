/- Stability under closed substitution, including closures in merged tables.
   Needed when the evaluator links precomputed globals under local binders. -/
import Builtin
namespace Hierarchy
open Bridge

def combineD (d q : Dict) : Dict := fun x => (d x).or (q x)

theorem closed_sub {e xs} (p : inScope xs e = true) (d : Dict)
    (h : ∀ x ∈ xs, d x = none) : replace d e = e := by
  induction e generalizing xs d <;> simp [replace,inScope] at *
  case v x => rw [h x p];rfl
  case ref ih | obj ih => exact ih p d h
  case cell i j | ap i j => exact ⟨i p.1 d h,j p.2 d h⟩
  case lam i =>
    refine i p _ ?_
    intro x m
    unfold hide
    split
    · rfl
    · exact h x ((List.mem_append.mp m).resolve_left (by assumption))

theorem twice_sub (b) {d : Dict} (ok : fits d) (q) :
    replace q (replace d b) = replace (combineD d q) b := by
  induction b generalizing d q <;> simp only [replace]
  case v x =>
    unfold combineD
    cases e : d x with
    | none => rfl
    | some v => exact closed_sub (ok _ _ e) _ (by simp)
  case lam p b ih =>
    rw [ih (hide_fits ok _)]
    have : combineD (hide (names p) d) (hide (names p) q) =
        hide (names p) (combineD d q) := by
      funext x; by_cases h : x ∈ names p <;> simp [hide,combineD,h]
    rw [this]
  case ref i | obj i => rw [i ok]
  case cell i j | ap i j => rw [i ok,j ok]

def Stable (e : E) := ∀ d, fits d → replace d e = e

theorem Stable.cell {k u v} : Stable (.cell k u v) ↔ Stable u ∧ Stable v := by
  simp [Stable,replace,forall_and]

theorem Stable.obj {v} : Stable (.obj v) ↔ Stable v := by simp [Stable,replace]
theorem Stable.ap {u v} : Stable (.ap u v) ↔ Stable u ∧ Stable v := by
  simp [Stable,replace,forall_and]

theorem dict_mem {bs : Bindings} {x} : x ∈ bs.map Prod.fst ↔ ∃ a, dict bs x = some a := by
  induction bs with
  | nil => simp [dict]
  | cons z zs ih =>
    obtain ⟨y,t⟩ := z
    by_cases h : x = y <;> simp [dict,h,ih]

theorem Stable.beta {p b a bs} (s : Stable (.lam p b)) (h : bindArgs p a = some bs) :
    Stable (replace (dict bs) b) := by
  obtain ⟨e,f,_⟩ := binding h nilEnv
  intro d hd
  have u := s d hd
  simp only [replace,E.lam.injEq,true_and] at u
  rw [twice_sub _ f]
  have r : combineD (dict bs) d = combineD (hide (names p) d) (dict bs) := by
    funext x
    by_cases m : x ∈ names p
    · obtain ⟨v,r⟩ := dict_mem.mp (e.symm ▸ m : x ∈ bs.map Prod.fst)
      simp [combineD,hide,m,r]
    · cases r : dict bs x with
      | none => simp [combineD,hide,m,r]
      | some t => exact (m (e ▸ (dict_mem.mpr ⟨t,r⟩))).elim
  rw [r,← twice_sub _ (hide_fits hd _),u]

open Overlay
theorem stable_pack {xs} : Stable (fields xs) ↔ Clean Stable xs := by
  induction xs with
  | nil => simp [Stable,fields,Clean,replace]
  | cons z zs ih =>
    change Stable (.cell (some z.1) z.2 (fields zs)) ↔ _
    rw [Stable.cell,ih];simp [Clean]

theorem stable_unpack {v} (h : Stable v) : Clean Stable (unpack v) := by
  induction v <;> try exact fun _ l => by cases l
  case cell k x t _ ih =>
    cases k with
    | none => intro _ l;cases l
    | some k =>
      obtain ⟨u,v⟩ := Stable.cell.mp h
      rw [unpack]
      intro z l
      rcases List.mem_cons.mp l with rfl|l
      · exact u
      · exact ih v _ l

theorem stable_nest (n : Nat) : Safe sz Stable (nested n) := by
  induction n with
  | zero => intro x y _ h; exact ⟨h,Nat.le_add_left ..⟩
  | succ n ih =>
    intro x y p q
    cases x <;> cases y <;> try exact ⟨q,Nat.le_add_left ..⟩
    case obj.obj x y =>
      obtain ⟨g,l⟩ := scan_size (fee:=fieldFee) ih (stable_unpack (Stable.obj.mp p)) (stable_unpack (Stable.obj.mp q))
      refine ⟨Stable.obj.mpr (stable_pack.mpr g.clean),?_⟩
      rw [nested,sz,sz,sz,pack_cost]
      have := unpack_cost x; have := unpack_cost y;omega

theorem stable_table {xs f} (v : Stable (table xs f)) : Clean Stable xs := by
  cases f with
  | none => exact stable_pack.mp (Stable.obj.mp v)
  | some t => obtain ⟨_,_⟩ := t;exact stable_pack.mp (Stable.obj.mp (Stable.cell.mp v).1)

theorem stable_merge {xs ys f g n} (u : Stable (table xs f)) (v : Stable (table ys g)) :
    Stable (deepMerge n xs ys f g) := by
  obtain ⟨d,_⟩ := scan_size (fee:=fieldFee) (stable_nest n) (stable_table u) (stable_table v)
  have r := Stable.obj.mpr (stable_pack.mpr d.clean)
  cases g with
  | some t =>
    obtain ⟨_,_⟩ := t
    exact Stable.cell.mpr ⟨r,(Stable.cell.mp v).2⟩
  | none =>
    cases f with
    | none => exact r
    | some t => obtain ⟨_,_⟩ := t;exact Stable.cell.mpr ⟨r,(Stable.cell.mp u).2⟩

theorem stable_fold {f a xs} (h : Stable f) (k : Stable a) (l : Stable (arr xs)) :
    Stable (foldExpr f a xs) := by
  induction xs generalizing a with
  | nil => exact k
  | cons x xs ih =>
    obtain ⟨u,w⟩ := Stable.cell.mp l
    exact ih (Stable.ap.mpr ⟨h,Stable.cell.mpr ⟨k,Stable.cell.mpr ⟨u,by intro d hd; rfl⟩⟩⟩) w

theorem stable_map {f xs} (h : Stable f) (l : Stable (arr xs)) :
    Stable (arr (xs.map (E.ap f))) := by
  induction xs with
  | nil => exact l
  | cons x xs ih =>
    obtain ⟨u,w⟩ := Stable.cell.mp l
    exact Stable.cell.mpr ⟨Stable.ap.mpr ⟨h,u⟩,ih w⟩

theorem stable_sublist {xs ys : List E} (s : ys.Sublist xs)
    (h : Stable (arr xs)) : Stable (arr ys) := by
  induction s with
  | slnil => exact h
  | cons _ _ ih => exact ih (Stable.cell.mp h).2
  | cons₂ _ _ ih => exact Stable.cell.mpr ⟨(Stable.cell.mp h).1,ih (Stable.cell.mp h).2⟩

theorem stable_run {phase e v} (t : Run phase e v) (s : Stable e) : Stable v := by
  induction t with
  | literal | builtin | lambda | nil | partialFold | partialMap | partialFilter => exact s
  | short | both | scalar | join => intro d _;rfl
  | @keys xs fb =>
    intro d _
    unfold keyArray
    induction keyNames xs with
    | nil => rfl
    | cons k ks ih =>
      change E.cell none (.lit "str" k) (replace d (arr (ks.map (E.lit "str")))) = _
      rw [ih]; rfl
  | global _ i => apply i;simpa [Stable,replace] using s
  | object _ i => exact Stable.obj.mpr (i (Stable.obj.mp s))
  | cell _ _ i j =>
    obtain ⟨p,q⟩ := Stable.cell.mp s
    exact Stable.cell.mpr ⟨i p,j q⟩
  | strict _ _ _ i j k =>
    obtain ⟨p,q⟩ := Stable.ap.mp s
    exact k (Stable.ap.mpr ⟨i p,j q⟩)
  | lazy _ _ _ i j =>
    obtain ⟨p,q⟩ := Stable.ap.mp s
    exact j (Stable.ap.mpr ⟨i p,q⟩)
  | beta m _ i => exact i ((Stable.ap.mp s).1.beta m)
  | lookup m => exact stable_table (Stable.ap.mp s).1 _ (find_mem m)
  | fallback _ m _ i => exact i ((Stable.cell.mp (Stable.ap.mp s).1).2.beta m)
  | branchT _ _ _ i => exact i (Stable.cell.mp (Stable.cell.mp (Stable.ap.mp s).2).2).1
  | branchF _ _ _ i => exact i (Stable.cell.mp (Stable.cell.mp (Stable.cell.mp (Stable.ap.mp s).2).2).2).1
  | fold _ i =>
    obtain ⟨u,v⟩ := Stable.ap.mp s
    exact i (stable_fold (Stable.ap.mp u).2 (Stable.cell.mp v).1
      (Stable.cell.mp (Stable.cell.mp v).2).1)
  | filter _ sel _ => exact stable_sublist sel.sublist (Stable.ap.mp s).2
  | map _ i =>
    obtain ⟨u,v⟩ := Stable.ap.mp s
    exact i (stable_map (Stable.ap.mp u).2 v)
  | merge =>
    obtain ⟨u,v⟩ := Stable.cell.mp (Stable.ap.mp s).2
    exact stable_merge u (Stable.cell.mp v).1

end Hierarchy
