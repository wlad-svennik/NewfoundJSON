/- Build one checked named program per span k+2. Prove evaluation, exact
   span and the lower bound on the flat input family independently. -/
import Square
namespace Hierarchy.Witness
open Bridge Phase LevelSpan

def pairPat := P.cons (.hi "$a") (.cons (.hi "$i") .nil)

def step (f : E → E) := E.lam pairPat (f (.v "$a"))
def fold (f : E → E) (a : E) :=
  E.ap (.ap (.fn "Fold") (step f)) (arr [a,.g "INPUT"])

def term : Nat → E
  | 0 => fold dup z
  | j+1 => applyDown j (fold sq (seed j))

def result (k n : Nat) := tree (tower k n)

theorem pair_args {x y} (h : Closed x) (g : Closed y) :
    bindArgs pairPat (arr [x,y]) = some [("$a",x),("$i",y)] := by
  simp [bindArgs,pairPat,arr,h.1,g.1]

def StepSpec (f : E → E) :=
  ∀ {x y}, Closed x → Closed y → Closed (f x) ∧
    replace (dict [("$a",x),("$i",y)]) (f (.v "$a")) = f x

theorem sq_spec : StepSpec sq := fun h _ => ⟨sq_closed h,rfl⟩
theorem dup_spec : StepSpec dup := fun h _ => ⟨dup_closed h,rfl⟩

theorem run_fold {f : E → E} (s : StepSpec f) {xs : List E} {u a}
    (r : Run eval u a) (c : Closed a) (p : pureJSON (arr xs) = true) :
    Run eval (foldExpr (step f) u xs) (it f xs.length a) := by
  induction xs generalizing u a with
  | nil => exact r
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp p
    have y := data_closed hx
    obtain ⟨d,l⟩ := s c y
    have z : Run eval (.ap (step f) (arr [u,x])) (f a) := by
      refine .strict .lambda (.cell r (.cell y.2 .nil)) (.beta (pair_args c y) ?_)
      rw [l];exact d.2
    rw [foldExpr,List.length_cons,show xs.length + 1 = 1 + xs.length by omega,it_add]
    exact ih z d hs

theorem execute_fold {f : E → E} (s : StepSpec f) {a}
    (c : Closed a) (b : ∀ σ, link σ (step f) = step f)
    (d : ∀ σ, link σ a = a) {xs : List E} (p : pureJSON (arr xs) = true) :
    Run eval (link (initial (arr xs)) (fold f a)) (it f xs.length a) := by
  let σ := initial (arr xs)
  change Run eval (.ap (.ap (.fn "Fold") (link σ (step f)))
      (arr [link σ a, .ref "INPUT" (arr xs)])) _
  rw [b,d]
  exact .strict (.strict .builtin .lambda (.partialFold rfl))
    (.cell c.2 (.cell (.global (data_closed p).2) .nil)) (.fold (run_fold s c.2 c p))

theorem link_seed (j σ) : link σ (seed j) = seed j := by cases j <;> rfl

theorem link_down (j σ e) :
    link σ (applyDown j e) = applyDown j (link σ e) := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih => rw [applyDown,ih,link,link_seed,applyDown]

theorem computes (k) (xs : List E) (p : pureJSON (arr xs) = true) :
    Native.Exec (initial (arr xs)) [] (term k) (result k xs.length) := by
  apply Native.Exec.done
  cases k with
  | zero => exact execute_fold (a:=z) dup_spec ⟨rfl,.literal⟩ (fun _ => rfl) (fun _ => rfl) p
  | succ j =>
    rw [term,link_down]
    exact descend (execute_fold sq_spec (seed_closed j) (fun _ => rfl) (link_seed j) p)

theorem seed_ok (j d) : scanDepth known blank d (seed j) = true := by
  cases j <;> simp [seed,copy,twice,sq,dup,arr,scanDepth,names,enter] <;> omega

theorem down_ok (j : Nat) (d e) (ok : scanDepth known blank (d-((j+1:Nat):Int)) e = true) :
    scanDepth known blank d (applyDown j e) = true := by
  induction j generalizing e with
  | zero =>
    simp at ok
    rw [applyDown,scanDepth]
    simp [z,scanDepth,ok]
  | succ j ih =>
    apply ih
    rw [scanDepth,seed_ok,show d-((j+1:Nat):Int)-1=d-((j+1+1:Nat):Int) by omega,ok];rfl

theorem checked (k) : accepts known [] (term k) = true := by
  cases k with
  | zero => decide
  | succ j =>
    apply down_ok
    simp [fold,step,pairPat,sq,arr,scanDepth,seed_ok,enter,names,known,addName]
    exact seed_ok _ _

theorem well_formed (k) : regular [] (term k) := by
  have r : ∀ j, Regular (seed j) := by
    intro j;cases j <;> simp [seed,twice,sq,copy,dup,arr,Regular,Spine]
  have d : ∀ j e, Regular e → Regular (applyDown j e) := by
    intro j
    induction j with
    | zero => exact fun _ p => ⟨p,trivial⟩
    | succ j ih => exact fun _ p => ih _ ⟨p,r j⟩
  cases k with
  | zero => simp [regular,term,fold,z,dup,arr,step,Regular,Spine]
  | succ j => exact d _ _ (by simp [fold,sq,step,arr,Regular,Spine,r])

theorem seed_band (j) :
    band zero (seed j) = (if j = 0 then -1 else -2,0) := by
  cases j <;> rfl

theorem band_down (j : Nat) (e) :
    (band zero (applyDown j e)).1 = min 0 ((band zero e).1 + (j+1:Int)) ∧
    (band zero (applyDown j e)).2 = max (j+1:Int) ((band zero e).2 + (j+1:Int)) := by
  induction j generalizing e with
  | zero =>
    have p := band_root (δ:=zero) (by intro x; exact ⟨Int.le_refl _,Int.le_refl _⟩) e
    simp only [applyDown,z,band,combine];omega
  | succ j ih =>
    rw [applyDown]
    obtain ⟨p,q⟩ := ih (.ap e (seed j))
    simp only [band,combine,seed_band] at p q
    have pos := band_root (δ:=zero) (by intro x;exact ⟨Int.le_refl _,Int.le_refl _⟩) e
    split at p <;> omega

theorem span_exact (k) : fast zero [] (term k) = k+2 := by
  cases k with
  | zero => rfl
  | succ j =>
    let b := fold sq (seed j)
    have r : (band zero b).2 = 2 ∧ (band zero b).1 = (if j = 0 then -1 else -2) := by
      unfold b
      cases j <;> constructor <;> rfl
    obtain ⟨l,u⟩ := band_down j b
    change ((band zero (applyDown j b)).2 - (band zero (applyDown j b)).1).toNat = _
    split at r <;> omega

def sample (n : Nat) := List.replicate n z

theorem sample_ok (n) : pureJSON (arr (sample n)) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih⟩

theorem sample_size (n) : sz (arr (sample n)) = n * (sz z + 1) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sz (.cell none z (arr (sample n))) = _
    rw [sz,ih,keyLen,Nat.succ_mul];omega

theorem result_large (k n) : tower (k+1) n ≤ sz (result k (sample n).length) := by
  rw [result,sample,List.length_replicate]
  exact tree_size _

end Hierarchy.Witness
