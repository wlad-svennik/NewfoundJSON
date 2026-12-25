import Tree
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
def fbSpan : Fallback → Nat
  | none => 0
  | some (p,b) => width (.lam p b)
def modeSpan : Mode → Nat
  | .fields fb => fbSpan fb
  | _ => 0
theorem binWidth {o} (h : Bin o) : String.utf8ByteSize o ≤ 6 := by
  simp [Bin] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem primWidth {o} (h : Builtin L o) : String.utf8ByteSize o ≤ 6 := by
  rcases h with ⟨_,rfl|rfl⟩|h
  · decide
  · decide
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem named {z p} (h : z ∈ names p) : String.utf8ByteSize z ≤ patternWidth p := by
  induction p with
  | hi x | lo x => simp [names] at h;rw [h];exact Nat.le_refl _
  | nil => cases h
  | cons p q ih ik =>
    rw [patternWidth];rcases List.mem_append.mp h with a|a
    · exact Nat.le_trans (ih a) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ik a) (Nat.le_max_right _ _)

theorem Shape.widthOK {ρ md u} (sh : Shape L ρ md u x)
    (cap : L.cap ≤ w) (six : 6 ≤ w)
    (h : ∀ z i, (z,i) ∈ u.uses → width (ρ z) ≤ w) :
    width x ≤ w ∧ modeSpan md ≤ w := by
  induction sh with
  | var => exact ⟨h _ _ (.head _),Nat.zero_le _⟩
  | atom a => exact ⟨Nat.le_trans a cap,Nat.zero_le _⟩
  | prim b => exact ⟨Nat.le_trans (primWidth b) six,Nat.zero_le _⟩
  | nil | empty => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | @lam p q i b ρ r hp _ hc _ ih =>
    have pp := Nat.le_trans hc.2.2 cap
    refine ⟨Nat.max_le.mpr ⟨pp,(ih ?_).1⟩,Nat.zero_le _⟩
    intro z j hj;unfold shadow;split
    · exact Nat.le_trans (named (by assumption : z ∈ names p)) pp
    · apply h z j; simp [Expr.uses,Depth.minusNames,← patNames hp,hj, *]
  | array _ ih => exact ⟨(ih h).1,Nat.zero_le _⟩
  | @obj ρ fb xs vs i _ ih =>
    obtain ⟨k,l⟩ := ih h
    cases fb <;> simp only [table,width,modeSpan,fbSpan,keyWidth] at * <;> omega
  | fallback _ ih =>
    have := (ih fun z j hj => h z j (List.mem_append_left _ hj)).1
    exact ⟨Nat.zero_le _,this⟩
  | neg _ ih =>
    have := (ih fun z j hj => h z j (List.mem_append_left _ hj)).1
    exact ⟨Nat.max_le.mpr ⟨Nat.le_trans (by decide : "neg".utf8ByteSize ≤ 6) six,this⟩,Nat.zero_le _⟩
  | app _ _ ia ib | bin _ _ _ ia ib | field _ _ _ ia ib | item _ _ ia ib =>
    have pa := (ia fun z j hj => h z j (List.mem_append_left _ hj)).1
    have pb := ib fun z j hj => h z j (List.mem_append_right _ hj)
    try rename_i hb _ _; have hh := binWidth hb
    simp only [width,keyWidth,modeSpan,binary,arr,List.foldr] at *
    omega

noncomputable def ceiling (K : Nat) := (K+floatLimit+10)*(K+1)+1
theorem wide (K : Nat) : K+floatLimit+10 ≤ ceiling K := by
  unfold ceiling;rw [Nat.mul_succ];omega
theorem within {K} (a : L.cap ≤ K) (b : n ≤ K) : chunk L*n+1 ≤ ceiling K :=
  Nat.add_le_add_right (Nat.mul_le_mul (by unfold chunk;omega) (by omega)) _

theorem arrWidth {xs} : width (arr xs) ≤ w ↔ ∀ x ∈ xs, width x ≤ w := by
  induction xs with
  | nil => simp [arr,width]
  | cons a xs ih =>
    change width (.cell none a (arr xs)) ≤ w ↔ _
    simp [width,keyWidth,Nat.max_le,ih]
theorem fieldsWidth {xs} : width (fields xs) ≤ w ↔
    ∀ z ∈ xs, z.1.utf8ByteSize ≤ w ∧ width z.2 ≤ w := by
  induction xs with
  | nil => simp [fields,width]
  | cons z xs ih =>
    change width (.cell (some z.1) z.2 (fields xs)) ≤ w ↔ _
    simp [width,keyWidth,Nat.max_le,ih,and_assoc]

theorem Val.span {K} (h : Val L c t x m) (strict : L.light = false) (a : L.cap ≤ K) (b : m ≤ K) :
    width x ≤ ceiling K := by
  have cap := wide K
  induction m using Nat.strongRecOn generalizing t x with
  | ind m ih =>
    have w := wpos c t.h.length
    cases h.view with
    | @lit j s _ k _ pos ksz sz =>
      have hi := within (n:=j) a (Nat.le_trans (Nat.le_mul_of_pos_left _ w) b)
      specialize ksz strict; specialize sz strict
      have := byteLe s
      rw [width];unfold chunk at ksz;omega
    | prim op _ => exact Nat.le_trans (primWidth op) (by omega)
    | reducer _ _ r =>
      obtain ⟨_,_,v⟩ := r
      have := ih _ (by omega) v (by omega)
      have four : "Fold".utf8ByteSize = 4 := rfl
      simp only [width,four];omega
    | predicate _ _ r =>
      obtain ⟨_,_,v⟩ := r
      have := ih _ (by omega) v (by omega)
      have six : "Filter".utf8ByteSize = 6 := rfl
      simp only [width,six];omega
    | part _ _ r =>
      obtain ⟨_,_,v⟩ := r
      have := ih _ (by omega) v (by omega)
      have three : "Map".utf8ByteSize = 3 := rfl
      simp only [width,three];omega
    | array _ _ _ s =>
      apply arrWidth.mpr;intro y hy
      obtain ⟨_,_,l,_,_,_,v⟩ := s.all hy
      exact ih _ (by omega) v (by omega)
    | @obj t xs n fb l _ r o =>
      have sz : width (fields xs) ≤ ceiling K := by
        apply fieldsWidth.mpr;intro z hz
        obtain ⟨_,_,le,⟨_,k⟩,_,_,v⟩ := r.all hz
        exact ⟨by omega,ih _ (by omega) v (by omega)⟩
      cases o with
      | nil => exact sz
      | some _ g =>
        obtain ⟨_,_,v⟩ := g
        have z := ih _ (by omega) v (by omega)
        simp only [table,width,keyWidth] at z ⊢;omega
    | @lam p q body ρ r t n _ hp _ hc sh s _ =>
      have pay := Nat.mul_pos (show 0 < 1+t.w by omega) w
      have pp := hc.2.2
      rw [width];apply Nat.max_le.mpr;refine ⟨by omega,(sh.widthOK (by omega) (by omega) ?_).1⟩
      intro z j hj
      by_cases hz : z ∈ names p
      · rw [shadow,if_pos hz,width];have := named hz;omega
      rw [shadow,if_neg hz]
      obtain ⟨_,u,le,hv⟩ := s.all (x := (z,j)) (by simp [Depth.minusNames,← patNames hp,hj,hz])
      change Wrap L _ _ (ρ z) _ at hv
      rcases hv with ⟨_,_,v⟩|⟨name,y,he,l,_,_,v⟩
      · exact ih _ (by omega) v (by omega)
      · rw [he,width];exact Nat.max_le.mpr ⟨by omega,ih _ (by omega) v (by omega)⟩

def side : Goal → Nat
  | .fields _ fb => fbSpan fb
  | _ => 0
theorem Work.span {g K} (h : Work L c g x m) (strict : L.light = false) (a : L.cap ≤ K) (b : m ≤ K) :
    width x ≤ ceiling K ∧ side g ≤ ceiling K := by
  have cap := wide K
  induction h with
  | done v | ref _ v =>
    obtain ⟨_,_,t⟩ := v
    have := t.span strict a b
    simp only [side,width];omega
  | bin op _ _ _ i j =>
    have := binWidth op
    have l := i (by omega);have r := j (by omega)
    simp only [side,width,keyWidth,binary,arr,List.foldr];omega
  | app _ _ _ i j | item _ _ _ i j | field _ _ _ i j =>
    have l := i (by omega);have r := j (by omega)
    simp only [side,width,keyWidth] at *;omega
  | @obj _ _ fb _ _ _ _ _ ih =>
    have := ih (by omega)
    cases fb <;> simp only [side,fbSpan,width,keyWidth,table] at * <;> omega
  | neg _ _ ih | array _ _ _ _ ih | fallback _ _ ih =>
    have := ih (by omega)
    have three : "neg".utf8ByteSize = 3 := rfl
    simp only [side,fbSpan,width,three] at *;omega
  | nil | empty => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
end Carry
