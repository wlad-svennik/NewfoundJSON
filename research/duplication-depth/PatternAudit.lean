import Queries
namespace Depth.Fast

def cols : Target → Port
  | .one p => p
  | .row _ => []

def isCol : Target → Bool
  | .one _ => true
  | _ => false

def nextCol (c : C) (i : Nat) : Target → Target
  | .row a => .one (c.kid a i)
  | .one _ => .one []

def rows (u : Port) (w : Nat) (xs : List Target) : List Target :=
  (u.filter (fun a => decide (a.k = .arr ∧ a.w = w) &&
    xs.any (fun x => decide (a ∈ cols x)))).map Target.row

/-- Gather the possible rows once at each tuple constructor. Neither
    repeated rows nor repeated paths can multiply the next frontier. -/
def group (c : C) (f : T) (u : Port) : Pat → List Target → Test
  | .bind uses, xs => each xs fun x =>
      one (isCol x) &&&? each (cols x) fun t =>
        one (decide (uses.length ≤ c.n)) &&&? each uses fun j =>
          one (decide (if 1 < uses.length then cp c t j ∧ t.up j ∈ c.kid f j else t ∈ c.kid f j))
  | .tuple w p, xs =>
      let r := group c f u p (rows u w xs)
      ⟨xs.all isCol && r.ok,1+xs.length+u.length*(1+xs.length)+r.ticks⟩
  | .endp, xs => each xs fun x => one (!isCol x)
  | .next i p ps, xs =>
      (each xs (fun x => one (!isCol x))) &&&?
      group c f u p (xs.map (nextCol c i)) &&&? group c f u ps xs

def Covered (u : Port) (xs : List Target) := ∀ x ∈ xs, cols x ⊆ u

theorem grouped {c : C} {u : Port} (f : T) (kids : ∀ t i, c.kid t i ⊆ u)
    (p : Pat) (xs : List Target) (h : Covered u xs) :
    (group c f u p xs).ok = true ↔ ∀ x ∈ xs, patOK c f p x = true := by
  induction p generalizing xs with
  | bind uses =>
    simp only [group,each_ok,both_ok,one_ok,decide_eq_true_eq]
    apply forall_congr';intro x;apply forall_congr';intro _
    cases x <;> simp [isCol,cols,patOK,UseOK]
  | endp =>
    simp only [group,each_ok,one_ok]
    apply forall_congr';intro x;apply forall_congr';intro _
    cases x <;> simp [isCol,patOK]
  | next i p ps ih ik =>
    have hm : Covered u (xs.map (nextCol c i)) := by
      intro y m;obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      cases x
      · simp [nextCol,cols]
      · exact kids _ _
    simp only [group,both_ok,each_ok,one_ok,ih _ hm,ik _ h,List.forall_mem_map]
    constructor
    · rintro ⟨l,a,b⟩ x m
      have := l x m;cases x
      · contradiction
      · exact Bool.and_eq_true_iff.mpr ⟨a _ m,b _ m⟩
    · intro v
      have aux (x) (m : x ∈ xs) := v x m
      refine ⟨fun x m => ?_,fun x m => ?_,fun x m => ?_⟩
      all_goals have z := aux x m;cases x <;> simp [nextCol,isCol,patOK] at *
      all_goals first | exact z.1 | exact z.2
  | tuple w p ih =>
    have hr : Covered u (rows u w xs) := by
      intro y m;obtain ⟨t,_,rfl⟩ := List.mem_map.mp m;simp [cols]
    simp only [group,Bool.and_eq_true,List.all_eq_true,ih _ hr]
    constructor
    · rintro ⟨a,b⟩ x m
      have l := a x m
      cases x with
      | row => contradiction
      | one port =>
        rw [patOK,List.all_eq_true]
        intro t e;split
        · rename_i hit
          apply b
          exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨h _ m e,Bool.and_eq_true_iff.mpr
            ⟨decide_eq_true hit,List.any_eq_true.mpr ⟨_,m,decide_eq_true e⟩⟩⟩,rfl⟩
        · rfl
    · intro v
      constructor
      · intro x m;have z := v x m;cases x <;> first | rfl | contradiction
      · intro y m
        obtain ⟨a,s,rfl⟩ := List.mem_map.mp m
        obtain ⟨_,q⟩ := List.mem_filter.mp s
        obtain ⟨t,e⟩ := Bool.and_eq_true_iff.mp q
        obtain ⟨x,g,k⟩ := List.any_eq_true.mp e
        have z := v x g
        cases x
        · rw [patOK,List.all_eq_true] at z
          simpa only [if_pos (of_decide_eq_true t)] using z a (of_decide_eq_true k)
        · contradiction

def pattern (ev : Evidence) (f a : T) (p : Pat) :=
  group ev.table f (a::pool ev) p [.one [a]]

@[simp] theorem pattern_ok (ev f a p) :
    (pattern ev f a p).ok = true ↔ patOK ev.table f p (.one [a]) = true := by
  have k (t i) : ev.table.kid t i ⊆ a::pool ev :=
    fun _ e => .tail _ (child_part ev t i e)
  rw [pattern,grouped f k]
  · simp
  · simp [Covered,cols]

end Depth.Fast
