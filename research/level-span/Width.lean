/- The exponent in the arity bound is attained at span two.
   With r+1 flattenings one can do more than with r at any fixed span. -/
import FlattenHierarchy

namespace Hierarchy.SafeFlatten.Width
open Bridge Phase LevelSpan Witness

/-- Use Z, ZX, ZXX, ... as distinct global names. -/
def name (j : Nat) := String.mk ('Z' :: List.replicate j 'X')

theorem inj {i j} (h : name i = name j) : i = j := by
  have l := congrArg List.length (String.mk.inj h)
  simpa using l

def rows (s : String) : E :=
  .ap (.ap (.fn "Map") (.lam (.lo "x") (.g s))) (.g s)

def chain : Nat → Decls
  | 0 => []
  | r+1 => (name r,true,rows (name (r+1))) :: chain r

def seedExpr := mapInput "x" z
def decls (r : Nat) : Decls := (name r,false,seedExpr) :: chain r
def lastExpr := E.g (name 0)

theorem sites (r) : count (decls r) = r := by
  change count (chain r) = r
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg Nat.succ ih

theorem check_chain {g : Known} {r : Nat} (use : g (name r) = true)
    (fresh : ∀ i, i < r → g (name i) = false) :
    accepts g (source (chain r)) lastExpr = true ∧ regular (source (chain r)) lastExpr := by
  induction r generalizing g with
  | zero => exact ⟨use,trivial⟩
  | succ r ih =>
    have u : addName g (name r) (name r) = true := by simp [addName]
    have f : ∀ i, i < r → addName g (name r) (name i) = false := by
      intro i l
      have ne : name r ≠ name i := fun h => Nat.ne_of_gt l (inj h)
      simp [addName,ne,fresh i (by omega)]
    obtain ⟨sc,rg⟩ := ih u f
    have ok := fresh r (by omega)
    simp [chain,source,accepts,wrap,scanDepth,rows,names,use,ok,sc,regular,Regular,rg]

theorem span_chain {δ : Cache} {r} (b : δ (name r) = (0,2)) :
    fast δ (source (chain r)) lastExpr = 2 := by
  induction r generalizing δ with
  | zero =>
    change width (δ (name 0)) = 2
    rw [b]
    rfl
  | succ r ih =>
    have e : band δ (wrap true (rows (name (r+1)))) = (0,2) := by
      simp only [wrap,if_true,rows,band,b]; rfl
    rw [chain,source,fast,e,ih (by simp)]
    rfl

theorem static (r) :
    accepts known (source (decls r)) lastExpr = true ∧
    regular (source (decls r)) lastExpr ∧ fast zero (source (decls r)) lastExpr = 2 := by
  have free : ∀ j, known (name j) = false := by
    intro j
    have h : "INPUT" ≠ name j := by
      intro a
      have h := congrArg (fun s : String => s.data.head?) a
      change some 'I' = some 'Z' at h
      contradiction
    simp [known,addName,h,noNames]
  have u : addName known (name r) (name r) = true := by simp [addName]
  have f : ∀ i, i < r → addName known (name r) (name i) = false := by
    intro i l
    have ne : name r ≠ name i := fun h => Nat.ne_of_gt l (inj h)
    simp [addName,ne,free]
  obtain ⟨sc,rg⟩ := check_chain u f
  rw [decls,source,accepts,regular,fast,free,sc,span_chain (r:=r) (by simp only [if_pos rfl];rfl)]
  exact ⟨rfl,⟨⟨⟨trivial,trivial⟩,trivial⟩,rg⟩,rfl⟩

def zeros (m : Nat) := arr (sample m)

theorem duplicate {σ : Defs} {s : String} {m} (h : σ s = zeros m) :
    ∃ w, T eval (link σ (rows s)) (arr ((List.replicate m (sample m)).map arr)) w := by
  rw [List.map_replicate]
  have p := sample_ok m
  have l : Run eval (.ref s (zeros m)) (zeros m) := .global (data_closed p).2
  have q : inScope [] (.ref s (zeros m)) = true := (data_closed p).1
  have r := mapConstant "x" q l p
  rw [sample,List.length_replicate] at r
  apply measure
  simp only [rows,link,h]
  exact .strict (.strict .builtin .lambda (.partialMap rfl)) l (.map r)

theorem run_chain {r : Nat} {σ : Defs} {m} (h : σ (name r) = zeros m) :
    ∃ w, Exec σ (chain r) lastExpr (zeros (m ^ (2 ^ r))) w := by
  induction r generalizing σ m with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_one]
    obtain ⟨w,a⟩ := measure (data_closed (sample_ok m)).2
    refine ⟨w+1,.done ?_⟩
    simp only [lastExpr,link,h]
    exact .global a
  | succ r ih =>
    obtain ⟨_,a⟩ := duplicate h
    have t := Post.flat (List.replicate m (sample m))
    have e : arr (List.replicate m (sample m)).flatten = zeros (m*m) := by
      unfold zeros sample; rw [rows_flatten]
    rw [e] at t
    have u : Native.save σ (name r) (zeros (m*m)) (name r) = zeros (m*m) := by
      simp [Native.save]
    obtain ⟨_,b⟩ := ih u
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.pow_mul,Nat.pow_two]
    exact ⟨_,.more a t b⟩

def result (r : Nat) (xs : List E) := zeros (xs.length ^ (2 ^ r))

theorem run (r) (xs : List E) (p : pureJSON (arr xs) = true) :
    ∃ w, Exec (initial (arr xs)) (decls r) lastExpr (result r xs) w := by
  obtain ⟨_,t⟩ := measure (mapInput_run "x" p (b:=z) rfl .literal)
  have h : Native.save (initial (arr xs)) (name r) (zeros xs.length) (name r) =
      zeros xs.length := by simp [Native.save]
  obtain ⟨_,u⟩ := run_chain h
  exact ⟨_,.more t .keep u⟩

theorem achieves (r) : count (decls r) = r ∧
    fast zero (source (decls r)) lastExpr = 2 ∧ SafeFlatten.Defines 2 (result r) := by
  obtain ⟨a,b,c⟩ := static r
  exact ⟨sites r,c,decls r,lastExpr,a,b,Nat.le_of_eq c,fun xs p => ⟨sample_ok _,run r xs p⟩⟩

/-- The bound is sharp independently of span. Even on flat zero arrays,
    one fewer site cannot produce this many entries for every input. -/
theorem necessary {ds t r} (sc : accepts known (source ds) t = true)
    (rg : regular (source ds) t)
    (u : ∀ n, ∃ w, Exec (initial (zeros n)) ds t (result r (sample n)) w) :
    r ≤ count ds := by
  apply Nat.le_of_not_gt
  intro h
  have lt : count ds + 1 ≤ r := by omega
  obtain ⟨k,b⟩ := arity sc rg
  let n := (sz z + 1) + (k + 2)
  obtain ⟨_,t⟩ := u n
  have a := b (sample_ok n) t
  rw [result,zeros,ar_arr,sample_size,sample,sample,List.length_replicate,List.length_replicate] at a
  have big : k + 2 ≤ n * (k + 2) := Nat.le_mul_of_pos_left _ (by unfold n; omega)
  have eq : n * n = n * (sz z + 1) + n * (k + 2) := Nat.mul_add _ _ _
  have cmp : n * (sz z + 1) + 1 + k < n^2 := by rw [Nat.pow_two]; omega
  have strict := Nat.pow_lt_pow_left cmp (Nat.ne_of_gt (Nat.pow_pos
    (n:=count ds) (by decide : 0 < 2)))
  rw [← Nat.pow_mul,Nat.mul_comm 2,← Nat.pow_succ] at strict
  have mono := Nat.pow_le_pow_right (show 0 < n by unfold n; omega)
    (Nat.pow_le_pow_right (by decide : 0 < 2) lt)
  exact Nat.not_lt_of_le a (Nat.lt_of_lt_of_le strict mono)

/-- Restrict only the number of flattenings, leaving the level span free. -/
def WithSites (budget : Nat) (F : List E → E) : Prop :=
  ∃ ds t, count ds ≤ budget ∧ accepts known (source ds) t = true ∧
    regular (source ds) t ∧ ∀ xs, pureJSON (arr xs) = true →
      pureJSON (F xs) = true ∧ ∃ w, Exec (initial (arr xs)) ds t (F xs) w

theorem exact_cost (r k) : WithSites k (result r) ↔ r ≤ k := by
  constructor
  · rintro ⟨ds,t,le,sc,rg,evals⟩
    exact Nat.le_trans (necessary sc rg (fun n => (evals _ (sample_ok n)).2)) le
  · intro le
    obtain ⟨sc,rg,_⟩ := static r
    exact ⟨decls r,lastExpr,by rwa [sites],sc,rg,fun xs p => ⟨sample_ok _,run r xs p⟩⟩

#print axioms exact_cost
#print axioms achieves
#print axioms necessary
end Hierarchy.SafeFlatten.Width
