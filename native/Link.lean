/- A compiler rewrite justified by an equality in Lean. Traversing a
   flat array or a list of fields no longer needs one stack frame per cell. -/
import Checker
namespace Native
open Bridge
abbrev Prefix := List (Option String × E)
def rebuild (ps : Prefix) (tail : E) : E :=
  ps.foldl (fun t p => .cell p.1 p.2 t) tail

def linkLoop (δ : Defs) (e : E) (ps : Prefix) : E :=
  match e with
  | .g x => rebuild ps (.ref x (δ x))
  | .ref x t => rebuild ps (.ref x (linkLoop δ t []))
  | .lam p b => rebuild ps (.lam p (linkLoop δ b []))
  | .obj xs => rebuild ps (.obj (linkLoop δ xs []))
  | .cell k a b => linkLoop δ b ((k,linkLoop δ a [])::ps)
  | .ap f a => rebuild ps (.ap (linkLoop δ f []) (linkLoop δ a []))
  | t => rebuild ps t

theorem linkLoop_eq (δ e ps) : linkLoop δ e ps = rebuild ps (link δ e) := by
  induction e generalizing ps <;> simp [linkLoop,link, *, rebuild]

def linkFast (δ e) := linkLoop δ e []
@[csimp] theorem link_eq_fast : link = linkFast := by
  funext δ e
  exact (linkLoop_eq δ e []).symm

#print axioms link_eq_fast
end Native
