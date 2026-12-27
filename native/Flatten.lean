/- Flatten is an eager operation on a complete binding. It does not add
   a callable value or a dispatch rule to the ordinary expression engine. -/
import Parser
namespace Native.Flatten
open Bridge

abbrev Decls := List (String × Bool × E)

def wrap (b : Bool) (e : E) := if b then E.ap (.fn "Flatten") e else e

def source : Decls → Bindings
  | [] => []
  | (x,c,e)::ds => (x,wrap c e)::source ds

inductive Post : Bool → E → E → Prop where
  | keep : Post false v v
  | flat (rows : List (List E)) :
      Post true (arr (rows.map arr)) (arr rows.flatten)

inductive Exec : Defs → Decls → E → E → Prop where
  | done : Run .eval (link σ e) v → Exec σ [] e v
  | more : Run .eval (link σ e) v → Post c v u →
      Exec (save σ x u) ds t r → Exec σ ((x,c,e)::ds) t r

def placementError :=
  "Flatten must cover a whole global definition or the final result"

def plain : E → Bool
  | .fn op => op != "Flatten"
  | .ap a b | .cell _ a b => plain a && plain b
  | .obj a | .lam _ a | .ref _ a => plain a
  | _ => true

def splitRoot : E → Bool × E
  | .ap (.fn "Flatten") e => (true,e)
  | e => (false,e)

def placed (ds : Bindings) (t : E) :=
  ds.all (fun d => plain (splitRoot d.2).2) && plain (splitRoot t).2

def enabled : Bindings → E → Bool
  | [], t => (splitRoot t).1
  | (_,e)::ds, t => (splitRoot e).1 || enabled ds t

/-- The empty string is not a source global name. A terminal Flatten is
    compiled to a final synthetic binding, with the same cached interval. -/
def decls : Bindings → E → Decls
  | [], t => if (splitRoot t).1 then [("",true,(splitRoot t).2)] else []
  | (x,e)::ds, t => (x,splitRoot e)::decls ds t

def result (t : E) : E := if (splitRoot t).1 then .g "" else t

theorem wrap_split (e) : wrap (splitRoot e).1 (splitRoot e).2 = e := by
  rw [splitRoot.eq_def]; split <;> rfl

/-- Each flag corresponds exactly to a root application. -/
theorem recover (ds t) : source (decls ds t) =
    ds ++ (if (splitRoot t).1 then [("",t)] else []) := by
  induction ds with
  | nil =>
    rw [decls]; split
    · rename_i p
      have h := wrap_split t
      rw [p] at h
      simp [source,p,h]
    · rfl
  | cons d ds ih =>
    obtain ⟨x,e⟩ := d
    rw [decls,source,wrap_split,ih];rfl

end Native.Flatten
