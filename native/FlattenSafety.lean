/- Termination for the eager Flatten extension. This argument is
   independent of the successful-run cost bound. -/
import Flatten

namespace Native.Flatten
open Bridge NewfoundJSON NewfoundJSON.Language

/-- A stored value may be used at any level, under any local binders.
    We ask for semantic reducibility, allowing already evaluated closures. -/
def Reusable (e : E) : Prop :=
  ∀ Γ k ρ, Sound (asCtx Γ) k (erase ρ e)

private theorem sound_step {Γ k t u} (s : Step t u) (h : Sound Γ k t) : Sound Γ k u := by
  obtain ⟨lo,r⟩ := h
  exact ⟨lo,fun d l σ v => (r d l σ v).next (s.subst σ)⟩

private theorem sound_steps {Γ k t u} (s : Steps t u) (h : Sound Γ k t) : Sound Γ k u := by
  induction s with
  | refl => exact h
  | one a =>
    have p := simulate a
    clear a
    induction p with
    | single z => exact sound_step z h
    | tail _ z ih => exact sound_step z ih
  | trans _ _ i j => exact j (i h)

theorem Reusable.run {e v} (h : Reusable e) (r : Run .eval e v) : Reusable v :=
  fun Γ k ρ => sound_steps (forward r ρ) (h Γ k ρ)

private theorem sound_pair {Γ k x y} :
    Sound Γ k (pair x y) ↔ Sound Γ k x ∧ Sound Γ k y := by
  constructor
  · intro p
    exact ⟨sound_step .fst p,sound_step .snd p⟩
  · rintro ⟨⟨lx,hx⟩,⟨ly,hy⟩⟩
    exact ⟨min lx ly,fun d hd σ v =>
      red_pair (hx d (by omega) σ v) (hy d (by omega) σ v)⟩

private theorem sound_array {Γ k ρ} {xs : List E} :
    Sound Γ k (erase ρ (arr xs)) ↔ ∀ x ∈ xs, Sound Γ k (erase ρ x) := by
  induction xs with
  | nil => exact ⟨by simp,fun _ => NewfoundJSON.fundamental .con⟩
  | cons x xs ih =>
    change Sound Γ k (pair (erase ρ x) (erase ρ (arr xs))) ↔ _
    rw [sound_pair,ih,List.forall_mem_cons]

/-- Each retained element has its original level. This works also for
    arrays of closures, with no requirement that the elements be data. -/
theorem Post.reusable {b v u} (p : Post b v u) (h : Reusable v) : Reusable u := by
  cases p with
  | keep => exact h
  | flat rows =>
    intro Γ k ρ
    apply sound_array.mpr
    intro x hx
    obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp hx
    have row := sound_array.mp (h Γ k ρ) (arr r) (List.mem_map.mpr ⟨r,hr,rfl⟩)
    exact sound_array.mp row x hx

private theorem sound_lam {Γ k m b} (h : Sound (extend k m Γ) k b) :
    Sound Γ (k+1) (.lam m b) := by
  obtain ⟨lo,u⟩ := h
  refine ⟨min k lo,?_⟩
  intro d hd σ v
  rw [height (by omega)]
  apply red_lam
  intro a xs ha ok
  rw [← ok.length,inst_lift]
  exact u d (by omega) _ (valid_match v ha ok)

private theorem sound_obj {Γ k x} (h : Sound Γ k x) : Sound Γ (k+1) (obj x) := by
  obtain ⟨lo,u⟩ := h
  refine ⟨min k lo,?_⟩
  intro d hd σ v
  rw [height (by omega)]
  exact red_obj (u d (by omega) σ v)

private theorem sound_app {Γ k f a} (hf : Sound Γ (k+1) f) (ha : Sound Γ k a) :
    Sound Γ k (app f a) := by
  obtain ⟨lf,u⟩ := hf
  obtain ⟨la,w⟩ := ha
  refine ⟨min k (min lf la),?_⟩
  intro d hd σ v
  have r := u d (by omega) σ v
  rw [height (by omega)] at r
  exact r.apply (w d (by omega) σ v)

def ReadyGlobals (g : Known) (σ : Defs) : Prop :=
  ∀ x, g x = true → Reusable (σ x)

/- Ordinary scanDepth, with the induction hypothesis for globals replaced
   by its semantic consequence. No inference rule for a callable Flatten. -/
private theorem scan_semantic {σ g} (gs : ReadyGlobals g σ) {s Γ ρ d e}
    (env : Locals s Γ ρ) (h : scanDepth g s d e = true) :
    Sound (asCtx Γ) (-d) (erase ρ (link σ e)) := by
  induction e generalizing s Γ ρ d <;> simp only [scanDepth,Bool.and_eq_true] at h
  case v x =>
    obtain ⟨i,eq,ok⟩ := env x d h
    simp only [link,erase,eq]
    exact NewfoundJSON.fundamental (.var ok)
  case g x => exact gs x h _ _ _
  case ref => cases h
  case lit | fn | nil => exact NewfoundJSON.fundamental .con
  case lam p b ih =>
    have u := ih (extend_locals env p _) h.2
    rw [extend_agrees] at u
    have v := sound_lam u
    rw [show -(d+1)+1 = -d by omega] at v
    exact v
  case obj ih =>
    have v := sound_obj (ih env h)
    rw [show -(d+1)+1 = -d by omega] at v
    exact v
  case cell i j => exact sound_pair.mpr ⟨i env h.1,j env h.2⟩
  case ap i j =>
    have f := i env h.1
    rw [show -(d-1) = -d+1 by omega] at f
    exact sound_app f (j env h.2)

theorem checked_root {σ g e} (gs : ReadyGlobals g σ)
    (h : scanDepth g blank 0 e = true) : Reusable (link σ e) := by
  intro Γ k ρ
  have eq := shift_depth (s:=blank) (t:=blank) (offset := -k)
    (fun _ _ => rfl) g 0 e
  rw [eq,Int.zero_add] at h
  have env : Locals blank Γ ρ := by intro x d z; cases z
  simpa only [Int.neg_neg] using scan_semantic gs env h

theorem Reusable.normalises {e} (h : Reusable e) : Terminates (erase nilEnv e) := by
  obtain ⟨lo,r⟩ := h (fun _ _ => false) 0 nilEnv
  have z := r lo (Int.le_refl _) Tm.var (fun i _ _ => red_var _ i)
  rw [sub_id] at z
  exact transfer z.sn

theorem Reusable.calls_end {e} (h : Reusable e) : CallsEnd e :=
  eval_accessible (safe h.normalises) e rfl

theorem ReadyGlobals.save {σ g v} (gs : ReadyGlobals g σ) (x : String)
    (h : Reusable v) : ReadyGlobals (addName g x) (Native.save σ x v) := by
  intro y hy
  by_cases he : x = y
  · subst y; simpa only [Native.save,if_pos rfl] using h
  · simp only [addName,if_neg he] at hy
    simpa only [Native.save,if_neg he] using gs y hy

theorem empty_ready : ReadyGlobals noNames emptyDefs := by
  intro y hy; cases hy

theorem Reusable.data {x} (p : pureJSON x = true) : Reusable x := by
  intro Γ k ρ
  have u := pure_data p ρ
  refine ⟨k,?_⟩
  intro d hd τ v
  rw [u.sub_eq]
  exact u.red _

/-- Every pending evaluation is accessible, including the very first one.
    Each successful declaration makes the next frame safe. A malformed
    argument may fail to match Post, in which case evaluation stops. -/
inductive SafeProgram : Defs → Decls → E → Prop where
  | done : CallsEnd (link σ e) → SafeProgram σ [] e
  | more : CallsEnd (link σ e) →
      (∀ {v u}, Run .eval (link σ e) v → Post c v u →
        SafeProgram (Native.save σ x u) ds t) →
      SafeProgram σ ((x,c,e)::ds) t

theorem unwrapped {g c e} (s : scanDepth g blank 0 (wrap c e) = true) :
    scanDepth g blank 0 e = true := by cases c <;> exact s

theorem prefix_safe {g σ ds t} (gs : ReadyGlobals g σ)
    (h : accepts g (source ds) t = true) : SafeProgram σ ds t := by
  induction ds generalizing g σ with
  | nil => exact .done (checked_root gs h).calls_end
  | cons entry ds ih =>
    obtain ⟨x,c,e⟩ := entry
    simp only [source,accepts,Bool.and_eq_true] at h
    have u := checked_root gs (unwrapped h.1.2)
    refine .more u.calls_end ?_
    intro v a r p
    exact ih (gs.save x (p.reusable (u.run r))) h.2

theorem checked_calls {ds t}
    (h : accepts noNames (source ds) t = true) : SafeProgram emptyDefs ds t :=
  prefix_safe empty_ready h

theorem result_reusable {g σ ds t v} (gs : ReadyGlobals g σ)
    (h : accepts g (source ds) t = true) (tr : Exec σ ds t v) : Reusable v := by
  induction tr generalizing g with
  | done r => exact (checked_root gs h).run r
  | more r p _ ih =>
    simp only [source,accepts,Bool.and_eq_true] at h
    have u := checked_root gs (unwrapped h.1.2)
    exact ih (gs.save _ (p.reusable (u.run r))) h.2

theorem checked_result {ds t v} (h : accepts noNames (source ds) t = true)
    (tr : Exec emptyDefs ds t v) : Terminates (erase nilEnv v) :=
  (result_reusable empty_ready h tr).normalises

#print axioms Post.reusable
#print axioms checked_calls
#print axioms checked_result
end Native.Flatten
