/- The old span hierarchy remains strict. The new arity bound already
   gives a transformation outside the union of the old classes. -/
import SafeFlatten
import Rows

namespace Hierarchy.SafeFlatten
open Bridge Phase LevelSpan Witness

def count : Decls → Nat
  | [] => 0
  | (_,c,_)::ds => if c then count ds + 1 else count ds

theorem budget_exact (ds n) : budget ds n = n ^ (2 ^ count ds) := by
  induction ds generalizing n with
  | nil => simp [budget,count]
  | cons d ds ih =>
    obtain ⟨x,c,e⟩ := d
    cases c
    · exact ih _
    · change budget ds (n*n) = n ^ (2 ^ (count ds + 1))
      rw [ih,Nat.pow_succ,Nat.mul_comm _ 2,Nat.pow_mul,Nat.pow_two]

theorem arity {ds t} (sc : accepts known (source ds) t = true)
    (rg : regular (source ds) t) :
    ∃ k, ∀ {x v w}, pureJSON x = true → Exec (initial x) ds t v w →
      ar v ≤ (sz x + k) ^ (2 ^ count ds) := by
  obtain ⟨k,_,_,f⟩ := upper sc rg (Nat.le_succ (fast zero (source ds) t))
  refine ⟨k,?_⟩
  intro x v w p run
  have a := (f p run).1
  rw [budget_exact] at a
  cases v <;> try exact Nat.zero_le _
  exact a.2.2

/-- The same comparison domain as Hierarchy.Defines. -/
def Defines (H : Nat) (F : List E → E) : Prop :=
  ∃ ds t, accepts known (source ds) t = true ∧ regular (source ds) t ∧
    fast zero (source ds) t ≤ H ∧ ∀ xs, pureJSON (arr xs) = true →
      pureJSON (F xs) = true ∧ ∃ w, Exec (initial (arr xs)) ds t (F xs) w

/-- Flatten the whole result by inserting a fresh final binding.
    SQUARE := <Flatten> <<Map> {x: <<Map> {y: 0}> INPUT}> INPUT;
    SQUARE -/
def squareDecls : Decls := [("SQUARE",true,rowsExpr)]

theorem square : Defines 2 ConcatBoundary.squareArray := by
  refine ⟨squareDecls,.g "SQUARE",by decide,?_,by decide,?_⟩
  · exact ⟨⟨trivial,rows_checked.2.1⟩,trivial⟩
  intro xs hx
  obtain ⟨w,t⟩ := rows_trace hx
  have p : pureJSON (ConcatBoundary.squareArray xs) = true := sample_ok _
  refine ⟨p,?_⟩
  let rs := List.replicate xs.length (List.replicate xs.length z)
  have post := Post.flat rs
  have eq : arr rs.flatten = ConcatBoundary.squareArray xs := by
    unfold rs ConcatBoundary.squareArray
    rw [rows_flatten]
  rw [eq] at post
  obtain ⟨_,r⟩ := measure (data_closed p).2
  exact ⟨_,.more t post (.done (.global r))⟩

theorem separation : Defines 2 ConcatBoundary.squareArray ∧
    ∀ H, ¬ Hierarchy.Defines H ConcatBoundary.squareArray :=
  ⟨square,ConcatBoundary.no_square⟩

def ordinary : Bindings → Decls
  | [] => []
  | (x,e)::ds => (x,false,e)::ordinary ds

theorem source_ordinary (ds) : source (ordinary ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => cases d; simp [ordinary,source,wrap,ih]

theorem embed_exec {σ ds t v} (r : Native.Exec σ ds t v) :
    ∃ w, Exec σ (ordinary ds) t v w := by
  induction r with
  | done e => obtain ⟨_,u⟩ := measure e; exact ⟨_,.done u⟩
  | more e _ ih =>
    obtain ⟨_,u⟩ := measure e
    obtain ⟨_,b⟩ := ih
    exact ⟨_,.more u .keep b⟩

theorem embed {H F} (d : Hierarchy.Defines H F) : Defines H F := by
  obtain ⟨ds,e,s,r,h,u⟩ := d
  refine ⟨ordinary ds,e,by rwa [source_ordinary],by rwa [source_ordinary],
    by rwa [source_ordinary],?_⟩
  exact fun xs p => ⟨(u xs p).1,embed_exec (u xs p).2⟩

private theorem zero_exec {δ σ ds t v w} (l : fast δ (source ds) t ≤ 0)
    (r : Exec σ ds t v w) : Native.Exec σ (source ds) t v := by
  induction r generalizing δ with
  | done a => exact .done a.erase
  | more a p _ ih =>
    rw [source,fast,Nat.max_le] at l
    cases p with
    | keep => exact .more a.erase (ih l.2)
    | flat =>
      have f := l.1
      simp only [wrap,if_true,band,combine,width] at f
      omega

theorem at_zero {F} (d : Defines 0 F) : Hierarchy.Defines 0 F := by
  obtain ⟨ds,t,s,r,h,u⟩ := d
  refine ⟨source ds,t,s,r,h,?_⟩
  intro xs p
  obtain ⟨pure,_,run⟩ := u xs p
  exact ⟨pure,zero_exec h run⟩

theorem witness_out (k) : ¬ Defines (k+1) (bigTree k) := by
  rintro ⟨ds,e,sc,rg,h,u⟩
  obtain ⟨_,p,pp,q⟩ := upper sc rg h
  have poly := pp.sub (Poly.add (.mul .input (.const (sz z + 1))) (.const 1))
  obtain ⟨n,sep⟩ := separates poly k
  obtain ⟨_,run⟩ := (u _ (sample_ok n)).2
  have a := (q (sample_ok n) run).2.1
  rw [sample_size] at a
  exact Nat.not_lt_of_le (Nat.le_trans (result_large k n) a) sep

theorem strict (H : Nat) : ∃ F, Defines (H+1) F ∧ ¬ Defines H F := by
  cases H with
  | zero => exact ⟨_,embed Bottom.at_one,fun d => Bottom.not_zero (at_zero d)⟩
  | succ k => exact ⟨_,embed (witness_in k),witness_out k⟩

theorem hierarchy (H : Nat) : (∀ F, Defines H F → Defines (H+1) F) ∧
    ∃ F, Defines (H+1) F ∧ ¬ Defines H F := by
  refine ⟨?_,strict H⟩
  rintro F ⟨ds,t,s,r,h,u⟩
  exact ⟨ds,t,s,r,Nat.le.step h,u⟩

/-- Even arbitrarily high fixed span cannot realise unrestricted doubleOver. -/
theorem no_exponential (H) : ¬ Defines H (fun xs => arr (ConcatBoundary.doubleOver xs)) := by
  rintro ⟨ds,e,sc,rg,_,u⟩
  obtain ⟨_,q,_,pq,f⟩ := span_upper sc rg
  obtain ⟨n,l⟩ := (pq.sub (.add (.mul .input (.const (sz z + 1))) (.const 1))).diagonal
  obtain ⟨_,run⟩ := (u _ (sample_ok n)).2
  have b := (f (sample_ok n) run).1
  rw [ar_arr,ConcatBoundary.stage_length,sample_size,sample,List.length_replicate] at b
  exact Nat.not_lt_of_le b l

#print axioms arity
#print axioms separation
#print axioms embed
#print axioms hierarchy
#print axioms no_exponential
end Hierarchy.SafeFlatten
