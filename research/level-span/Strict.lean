/- Separate transformations, so changing algorithms at lower span cannot
   avoid the lower bound. The first step uses a separate observation on atoms. -/
import Witness
namespace Hierarchy
open Bridge LevelSpan Witness

/-- All comparisons have the same domain, finite arrays of pure JSON.
    A definition must return the prescribed pure result on every array. -/
def Defines (H : Nat) (F : List E → E) : Prop :=
  ∃ ds e, accepts known ds e = true ∧ regular ds e ∧ fast zero ds e ≤ H ∧
    ∀ xs, pureJSON (arr xs) = true →
      pureJSON (F xs) = true ∧ Native.Exec (initial (arr xs)) ds e (F xs)

theorem inclusion {H K F} (l : H ≤ K) (d : Defines H F) : Defines K F := by
  obtain ⟨ds,e,s,r,h,u⟩ := d
  exact ⟨ds,e,s,r,Nat.le_trans h l,u⟩

def bigTree (k : Nat) (xs : List E) := result k xs.length

theorem witness_in (k) : Defines (k+2) (bigTree k) :=
  ⟨[],term k,checked k,well_formed k,Nat.le_of_eq (span_exact k),
    fun xs h => ⟨tree_pure _,computes k xs h⟩⟩

theorem witness_out (k) : ¬ Defines (k+1) (bigTree k) := by
  rintro ⟨ds,e,sc,rg,h,u⟩
  obtain ⟨p,pp,q⟩ := output_bound sc rg h
  have poly := pp.sub (Poly.add (.mul .input (.const (sz z + 1))) (.const 1))
  obtain ⟨n,sep⟩ := separates poly k
  have a := q (sample_ok n) (u _ (sample_ok n)).2
  rw [sample_size] at a
  exact Nat.not_lt_of_le (Nat.le_trans (result_large k n) a) sep

namespace Bottom
/-- Span zero allows no application. In particular, a literal at the
    root of an output cannot depend on the length of an input array. -/
def Head : E → Prop
  | .ref _ t => Head t
  | .ap .. => False
  | .v _ | .g _ => False
  | _ => True

def atom : E → Option (String × String)
  | .ref _ e => atom e
  | .lit k v => some (k,v)
  | _ => none

theorem head_eval {e v} (p : Head e) (r : Run .eval e v) :
    Head v ∧ atom v = atom e := by
  induction e generalizing v with
  | ref _ _ i => cases r with | global q => exact i p q
  | ap | v | g => contradiction
  | _ => cases r; exact ⟨trivial,rfl⟩

def Agree (g : Known) (σ τ : Defs) :=
  ∀ x, g x = true → Head (σ x) ∧ Head (τ x) ∧ atom (σ x) = atom (τ x)

theorem output {e g σ τ v w δ} (a : Agree g σ τ) (vl : valid δ)
    (sc : scanDepth g blank 0 e = true) (l : width (band δ e) ≤ 0)
    (r : Run .eval (link σ e) v) (s : Run .eval (link τ e) w) :
    Head v ∧ Head w ∧ atom v = atom w := by
  have z : Head (link σ e) ∧ Head (link τ e) ∧ atom (link σ e) = atom (link τ e) := by
    cases e with
    | g x => exact a x sc
    | v | ref => contradiction
    | ap f x =>
      have := band_root vl f
      simp only [width,band,combine] at l
      omega
    | _ => exact ⟨trivial,trivial,rfl⟩
  obtain ⟨h,p⟩ := head_eval z.1 r
  obtain ⟨k,q⟩ := head_eval z.2.1 s
  exact ⟨h,k,p.trans (z.2.2.trans q.symm)⟩

theorem same {g σ τ δ ds e v w} (a : Agree g σ τ) (vl : valid δ)
    (sc : accepts g ds e = true) (l : fast δ ds e ≤ 0)
    (r : Native.Exec σ ds e v) (s : Native.Exec τ ds e w) :
    atom v = atom w := by
  induction ds generalizing g σ τ δ with
  | nil =>
    cases r with
    | done u => cases s with
      | done t => exact (output a vl sc l u t).2.2
  | cons z ds ih =>
    obtain ⟨x,b⟩ := z
    simp only [accepts,Bool.and_eq_true] at sc
    rw [fast,Nat.max_le] at l
    cases r with
    | more u j => cases s with
      | more t k =>
        apply ih _ (δ:=update δ x b) _ sc.2 l.2 j k
        · intro y m
          by_cases h : x = y
          · subst y
            simp only [Native.save,if_pos rfl]
            exact output a vl sc.1.2 l.1 u t
          · simp only [addName,if_neg h] at m
            simp only [Native.save,if_neg h];exact a y m
        · intro y;unfold update;split
          · exact band_root vl _
          · exact vl y

def test := E.ap (.fn "==") (arr [.g "INPUT",.nil])

def isEmpty (xs : List E) := E.lit "bool" (toString xs.isEmpty)

theorem at_one : Defines 1 isEmpty := by
  refine ⟨[],test,by decide,?_,by decide,?_⟩
  · simp [regular,test,Regular,arr,Spine]
  intro xs p
  refine ⟨rfl,.done (.strict .builtin (.cell (.global (data_closed p).2) (.cell .nil .nil)) ?_)⟩
  change Run .call (.ap (.fn "==") (arr [arr xs,.nil])) (.lit "bool" (toString xs.isEmpty))
  apply Run.scalar rfl
  cases xs <;> rfl

theorem not_zero : ¬ Defines 0 isEmpty := by
  rintro ⟨ds,e,sc,_,l,u⟩
  have a : Agree known (initial (arr [])) (initial (arr [z])) := by
    intro x h
    simp [known,addName,noNames] at h
    subst x
    exact ⟨trivial,trivial,rfl⟩
  have b := same a (δ:=zero) (by intro x;exact ⟨Int.le_refl _,Int.le_refl _⟩) sc l
    (u [] rfl).2 (u [z] rfl).2
  contradiction
end Bottom

theorem strict (H : Nat) : ∃ F, Defines (H+1) F ∧ ¬ Defines H F := by
  cases H with
  | zero => exact ⟨_,Bottom.at_one,Bottom.not_zero⟩
  | succ k => exact ⟨_,witness_in k,witness_out k⟩

theorem hierarchy (H : Nat) : (∀ F, Defines H F → Defines (H+1) F) ∧
    ∃ F, Defines (H+1) F ∧ ¬ Defines H F :=
  ⟨fun _ => inclusion (Nat.le_succ _),strict H⟩

#print axioms strict
end Hierarchy
