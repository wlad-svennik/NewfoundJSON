/- Translate a checked expression to a higher-order numerical bound. Its
   weighted syntax has polynomial size and covers every successful evaluation. -/
import Scope
namespace Hierarchy
open Bridge LevelSpan Phase

variable {h i : Nat} {g : Known} {δ : Cache}
  {X : Type} {c : Ctx X} {R : World X} {base : Int} {s : Scope}

def valid (δ : Cache) := ∀ x, (δ x).1 ≤ 0 ∧ 0 ≤ (δ x).2

theorem stable_link {σ : Defs} {e depth} (gs : ∀ x, g x = true → Stable (σ x))
    (ok : scanDepth g s depth e = true) (d : Dict) (f : fits d)
    (b : ∀ x k, s x k = true → d x = none) :
    replace d (link σ e) = link σ e := by
  induction e generalizing depth s d <;> simp only [scanDepth,Bool.and_eq_true,link,replace] at *
  case v x => rw [b _ _ ok];rfl
  case g x => rw [gs x ok d f]
  case ref => contradiction
  case lam p e ih =>
    rw [ih ok.2 _ (hide_fits f _)]
    intro x k u
    unfold hide;split
    · rfl
    · rename_i l;rw [unused _ _ _ l] at u;exact b _ _ u
  case obj ih => rw [ih ok d f b]
  case cell l r | ap l r => rw [l ok.1 d f b,r ok.2 d f b]
  all_goals rfl

theorem paid_lambda {f : F (X × D i) i}
    (l : i+1 ≤ h) (u : Paid h (More c i) i f) :
    Paid h c (i+1) (fun n x a =>
      bump i (f n (x,a)) (read i (f n (x,K i 1)) + 1)) := by
  have z : i ≤ h := by omega
  have d := ((Paid.lam l u).ap (.lit (.const 1) i z) l).q z
  exact Paid.lam l (u.add ((d.wk i).add (.lit (.const 1) 0 (by omega)) |>.up z))

theorem obj_ready {m x} {a : D i} (u : Ready m i a x) :
    Ready m (i+1) (fun _ => bump i a 1) (.obj x) := by
  have q := u.1
  refine ⟨by simp only [sz,read,bump_num]; omega,?_⟩
  simp only [Parts]
  intro v w t
  cases t with
  | object r =>
    obtain ⟨a',b⟩ := parts_root u.2 r
    have p := a'.size
    refine ⟨⟨by simp only [sz,read,bump_num];omega,?_,.obj a'.value,?_⟩,
      by simp only [read,bump_num];omega⟩
    · rw [Narrow];exact a'.narrow
    · rw [Info,Walk];exact info_mono (raise _ 1) a'.info

def Big (R : World X) (e : E) : Prop := ∀ {n σ x d}, 2 ≤ n → R n σ x d → pad e ≤ n

theorem covered_top {b} (v : b.1 ≤ (0 : Int) ∧ 0 ≤ b.2) (l : covered h i b) :
    i ≤ h := by unfold covered at l;omega

theorem down_cover {b} (v : b.1 ≤ (0 : Int) ∧ 0 ≤ b.2) (l : covered h i (down b)) :
    ∃ j, i = j+1 ∧ covered h j b := by
  unfold covered down at *
  exact ⟨i-1,by omega,by dsimp at *;omega⟩

set_option maxHeartbeats 800000 in
theorem fundamental {e} (good : valid δ)
    (sc : scanDepth g s (base-i) e = true)
    (rg : Regular e) (cv : covered h i (band δ e))
    (wf : soundWorld R) (size : Big R e)
    (gs : GlobalOK h c R g δ) (ls : LocalsOK h c R base s) :
    Estimate h c R i (fun σ d => replace d (link σ e)) := by
  induction e generalizing i X s with
  | v x => exact ls x i (covered_top (band_root good _) cv) sc
  | g x =>
    obtain ⟨st,f,u,v⟩ := gs x i (covered_top (band_root good _) cv) sc cv
    refine ⟨f,u,?_⟩
    intro n σ y d l r
    simp only [link,replace,st l r d (wf r)]
    exact v l r
  | ref => contradiction
  | lit k v =>
    have l := covered_top (band_root good _) cv
    exact ⟨_,Paid.lit (.const (sz (.lit k v))) i l,fun _ _ =>
      val_ready (from_data (v:=.lit k v) rfl trivial (Nat.le_refl _) _)⟩
  | nil =>
    have l := covered_top (band_root good _) cv
    exact ⟨_,Paid.lit (.const 1) i l,fun _ _ => nil_ready ..⟩
  | fn op =>
    have l := covered_top (band_root good _) cv
    exact ⟨_,paid_builtin l,fun l _ => builtin_ready l _ op⟩
  | lam p b ih =>
    have l := covered_top (band_root good _) cv
    obtain ⟨j,rfl,v⟩ := down_cover (band_root good b) cv
    simp only [scanDepth,Bool.and_eq_true,
      show base-((j+1 : Nat):Int)+1 = base-j by omega] at sc
    have big : Big (Extend R p j) b := by
      intro n σ y d u r
      cases r with
      | raw z | bound z _ _ => exact size u z
    obtain ⟨f,w,z⟩ := ih sc.2 rg v (extend_ok wf) big (global_wk gs) (locals_ext ls l)
    refine ⟨_,paid_lambda l w,?_⟩
    intro n σ y d u r
    simp only [link,replace]
    apply lam_ready (f:=fun a => f n (y,a))
    · exact (z u (.raw r)).1
    intro t bs a va m
    rw [twice_sub _ (hide_fits (wf r) _)]
    exact z u (.bound r va m)
  | obj b ih =>
    have l := covered_top (band_root good _) cv
    obtain ⟨j,rfl,v⟩ := down_cover (band_root good b) cv
    rw [scanDepth,show base-((j+1 : Nat):Int)+1 = base-j by omega] at sc
    obtain ⟨f,w,z⟩ := ih sc rg v wf (fun u r => size u r) gs ls
    have t := Paid.lam l ((w.wk j).add (.lit (.const 1) j (by omega)))
    exact ⟨_,t,fun u r => obj_ready (z u r)⟩
  | cell k x y ix iy =>
    have l := covered_top (band_root good _) cv
    simp only [Regular] at rg
    simp only [scanDepth,Bool.and_eq_true] at sc
    simp only [covered,band,LevelSpan.combine] at cv
    have big : ∀ {n σ z d}, 2 ≤ n → R n σ z d →
        ar (.cell k x y) + pad x + pad y ≤ n := fun u r => size u r
    obtain ⟨f,w,z⟩ := ix sc.1 rg.2.1 (i:=i) (by unfold covered;omega)
      wf (fun u r => by have := big u r;omega) gs ls
    obtain ⟨a,p,b⟩ := iy sc.2 rg.2.2 (i:=i) (by unfold covered;omega)
      wf (fun u r => by have := big u r;omega) gs ls
    refine ⟨_,w.consB p l k,?_⟩
    intro n σ t d u r
    simp only [link,replace]
    apply cons_ready (z u r) (b u r)
    intro v q h
    have g := big u r
    cases k with
    | some _ => exact Nat.zero_le _
    | none =>
      rw [ar,spine_eval (rg.1 rfl) h]
      rw [ar] at g;omega
  | ap x y ix iy =>
    rw [scanDepth,Bool.and_eq_true,show base-i-1=base-((i+1:Nat):Int) by omega] at sc
    simp only [covered,band,LevelSpan.combine] at cv
    have l : covered h (i+1) (band δ x) := by unfold covered;omega
    have big : ∀ {n σ z d}, 2 ≤ n → R n σ z d → pad x + pad y ≤ n := fun u r => size u r
    obtain ⟨f,w,z⟩ := ix sc.1 rg.1 l wf (fun u r => by have := big u r;omega) gs ls
    obtain ⟨a,p,b⟩ := iy sc.2 rg.2 (i:=i) (by unfold covered;omega)
      wf (fun u r => by have := big u r;omega) gs ls
    exact ⟨_,w.appB p (covered_top (band_root good _) l),fun u r => app_ready (z u r) (b u r)⟩
end Hierarchy
