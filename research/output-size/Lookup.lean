import Symbolic
namespace Wire
open Bridge Native

theorem Rep.info {s v} (h : Rep (.data s) v) : Fits s v := by cases h; assumption

/-- For a key supplied at run time, take the largest field, including
    shadowed values. Opaque tails can always pay for any one member. -/
def widest : S → B
  | .nil => .num 0
  | .cell (some _) x xs => .peak (width x) (widest xs)
  | s => width s true false

theorem member_width {k xs v} (h : (k,v) ∈ xs) :
    measure v ≤ measure (fields xs) true false := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    rcases p with ⟨key,x⟩
    change measure v ≤ measure (.cell (some key) x (fields xs)) true false
    simp only [@measure.eq_def (.cell _ _ _) true false]
    rcases List.mem_cons.mp h with e|m
    · cases e; omega
    · have le := ih m
      split
      · rename_i he; rw [he] at le; change measure v ≤ 0 at le; omega
      · exact Nat.le_trans le (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))

theorem widest_ok {s k xs v} (h : Fits s (fields xs)) (m : (k,v) ∈ xs) :
    measure v ≤ (widest s).val := by
  induction xs generalizing s with
  | nil => cases m
  | cons p xs ih =>
    rcases p with ⟨key,x⟩
    have le := Nat.le_trans (member_width m) (bounds h true false)
    change Fits s (.cell (some key) x (fields xs)) at h
    cases s <;> try exact le
    case cell q a b =>
      rw [Fits] at h
      obtain ⟨_,_,e,hx,ht⟩ := h
      cases e
      rw [widest,B.val]
      rcases List.mem_cons.mp m with e|m
      · cases e; exact Nat.le_trans (bounds hx false false) (Nat.le_max_left ..)
      · exact Nat.le_trans (ih ht m) (Nat.le_max_right ..)

theorem member_pure {k xs v} (p : pureJSON (fields xs) = true) (h : (k,v) ∈ xs) :
    pureJSON v = true := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases a with ⟨key,x⟩
    change (pureJSON x && pureJSON (fields xs)) = true at p
    rcases List.mem_cons.mp h with e|m
    · cases e; exact (Bool.and_eq_true_iff.mp p).1
    · exact ih (Bool.and_eq_true_iff.mp p).2 m

/-- Keep the integer invariant through a dynamic lookup when every
    possible hit is an integer. The empty table has no hits. -/
def intFields : S → Bool
  | .nil => true
  | .cell (some _) (.atom true _) xs => intFields xs
  | _ => false

def hitShape (fs : S) : S :=
  if intFields fs then .atom true (widest fs) else .cap (widest fs)

theorem int_member {s k xs v} (h : Fits s (fields xs)) (m : (k,v) ∈ xs)
    (i : intFields s = true) : Num.isInt v = true := by
  induction xs generalizing s with
  | nil => cases m
  | cons p xs ih =>
    rcases p with ⟨key,x⟩
    change Fits s (.cell (some key) x (fields xs)) at h
    unfold intFields at i; split at i <;> try contradiction
    · rw [Fits] at h
      obtain ⟨_,_,e,hx,ht⟩ := h
      cases e
      rcases List.mem_cons.mp m with e|m
      · cases e; rw [Fits] at hx; exact hx.2.1 rfl
      · exact ih ht m i

theorem int_fit {v} {b : B} (h : Num.isInt v = true) (le : measure v ≤ b.val) :
    Fits (.atom true b) v := by
  rw [Fits]
  refine ⟨?_,fun _ => h,le⟩
  unfold Num.isInt at h; split at h <;> try contradiction
  exact ⟨_,_,rfl⟩

theorem hit_ok {s k xs v} (h : Fits s (fields xs)) (m : (k,v) ∈ xs) :
    Fits (hitShape s) v := by
  have le := widest_ok h m
  unfold hitShape; split
  · exact int_fit (int_member h m (by assumption)) le
  · rw [Fits]; exact ⟨member_pure h.pure m,le⟩

def project (s a : S) : Option S :=
  match s with
  | .obj fs => match a with
    | .key k => field k none fs
    | _ => some (hitShape fs)
  | .cap b => some (.cap b)
  | _ => none

theorem project_hit {s a xs k v out} (h : Fits s (.obj (fields xs)))
    (hx : Fits a (.lit "str" k)) (hl : findLast k xs = some v)
    (ok : project s a = some out) : Fits out v := by
  have hp := member_pure (xs:=xs) h.pure (find_mem hl)
  cases s <;> try cases ok
  case cap b =>
    rw [Fits]
    exact ⟨hp,Nat.le_trans (member_width (find_mem hl))
      (Nat.le_trans (Nat.le_add_left _ 2) (bounds h false false))⟩
  case obj fs =>
    rw [Fits] at h
    obtain ⟨_,e,hf⟩ := h
    cases e
    have dyn := hit_ok hf (find_mem hl)
    cases a <;> try (cases ok; exact dyn)
    case key key =>
      rw [Fits] at hx; cases hx
      exact (field_ok hf ok).2 _ hl

theorem project_ok {s a g x v out} (h : Fits s g) (hx : Fits a x)
    (ok : project s a = some out) (r : Run .call (.ap g x) v) : Fits out v := by
  have hp := h.pure
  cases r <;> try cases hp
  case fallback => simp [table,pureJSON] at hp
  case lookup fb hl =>
    cases fb
    · exact project_hit h hx hl ok
    · simp [table,pureJSON] at hp

end Wire
