/- Realise composition by concrete NewfoundJSON closures. Iterating the
   squaring combinator m times raises the iteration count to 2^m. -/
import Upper
namespace Hierarchy.Witness
open Bridge Phase

def z := E.lit "int" "0"
def dup (x : E) := arr [x,x]
def sq (f : E) := E.lam (.hi "$x") (.ap f (.ap f (.v "$x")))
def twice := E.lam (.hi "$f") (sq (.v "$f"))
def copy := E.lam (.hi "$x") (dup (.v "$x"))

def it (f : E → E) : Nat → E → E
  | 0, x => x
  | n+1, x => f (it f n x)

theorem it_add (f n k x) : it f (n+k) x = it f k (it f n x) := by
  induction k <;> simp [it, *]

def Closed (x : E) := inScope [] x = true ∧ Run eval x x

theorem scope_more {s t : List String} {e : E} (p : inScope s e = true)
    (h : ∀ x ∈ s, x ∈ t) : inScope t e = true := by
  induction e generalizing s t <;> simp [inScope] at *
  case v => exact h _ p
  case ref i | obj i => exact i p h
  case lam i =>
    apply i p
    intro x l
    rcases List.mem_append.mp l with l|l
    · exact List.mem_append.mpr (.inl l)
    · exact List.mem_append.mpr (.inr (h _ l))
  case cell i j | ap i j => exact ⟨i p.1 h,j p.2 h⟩

theorem sq_closed {f} (u : Closed f) : Closed (sq f) := by
  have p : inScope ["$x"] f = true := scope_more u.1 (by simp)
  exact ⟨by simp [sq,inScope,names,p],.lambda⟩

theorem dup_closed {v} (p : Closed v) : Closed (dup v) :=
  ⟨by simp [dup,arr,inScope,p.1],.cell p.2 (.cell p.2 .nil)⟩

theorem data_closed {x} (p : pureJSON x = true) : Closed x := by
  induction x <;> simp [pureJSON] at p
  case lit => exact ⟨rfl,.literal⟩
  case nil => exact ⟨rfl,.nil⟩
  case obj ih => exact ⟨(ih p).1,.object (ih p).2⟩
  case cell i j =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨(i p.1).1,(j p.2).1⟩,.cell (i p.1).2 (j p.2).2⟩

structure Represents (f : E) (F : E → E) : Prop where
  fn : Closed f
  pres : ∀ {x}, Closed x → Closed (F x)
  acts : ∀ {x g a}, Closed x → Run eval g f → Run eval a x → Run eval (.ap g a) (F x)

theorem twice_rep : Represents twice sq := by
  refine ⟨⟨rfl,.lambda⟩,fun h => sq_closed h,?_⟩
  intro x g a c r s
  refine .strict r s (.beta (bs:=[("$f",x)]) ?_ ?_)
  · simp [bindArgs,c.1]
  · change Run eval (sq x) (sq x)
    exact .lambda

theorem copy_rep : Represents copy dup := by
  refine ⟨⟨rfl,.lambda⟩,fun h => dup_closed h,?_⟩
  intro x g a c r s
  refine .strict r s (.beta (bs:=[("$x",x)]) ?_ ?_)
  · simp [bindArgs,c.1]
  · exact (dup_closed c).2

theorem square {f F} (h : Represents f F) : Represents (sq f) (fun x => F (F x)) := by
  refine ⟨sq_closed h.fn,fun c => h.pres (h.pres c),?_⟩
  intro x g a c r s
  refine .strict r s (.beta (bs:=[("$x",x)]) ?_ ?_)
  · simp [bindArgs,c.1]
  · simp only [replace,closed_sub h.fn.1 _ (by simp)]
    exact h.acts (h.pres c) h.fn.2 (h.acts c h.fn.2 c.2)

theorem squared {f F} (h : Represents f F) (n : Nat) :
    Represents (it sq n f) (it F (2^n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [it,Nat.pow_succ,Nat.mul_two]
    have eq : it F (2^n + 2^n) = fun x => it F (2^n) (it F (2^n) x) := by
      funext x; rw [it_add]
    rw [eq]
    exact square ih

def seed : Nat → E
  | 0 => copy
  | _+1 => twice

def applyDown : Nat → E → E
  | 0, e => .ap e z
  | k+1, e => applyDown k (.ap e (seed k))

def tree (n) := it dup n z

theorem seed_closed (j) : Closed (seed j) := by
  cases j
  · exact copy_rep.fn
  · exact twice_rep.fn

theorem descend {e j m} (h : Run eval e (it sq m (seed j))) :
    Run eval (applyDown j e) (tree (tower (j+1) m)) := by
  induction j generalizing e m with
  | zero =>
    exact (squared copy_rep m).acts (x:=z) ⟨rfl,.literal⟩ h .literal
  | succ j ih =>
    rw [applyDown,← tower_shift (j+1)]
    exact ih ((squared twice_rep m).acts (seed_closed j) h (seed_closed j).2)

theorem tree_pure (n) : pureJSON (tree n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨ih,Bool.and_eq_true_iff.mpr ⟨ih,rfl⟩⟩

theorem tree_size (n) : 2^n ≤ sz (tree n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change _ ≤ sz (dup (tree n))
    simp only [dup,arr,List.foldr,sz,Nat.pow_succ]
    omega

end Hierarchy.Witness
