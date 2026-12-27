import SizeLimit
import Relate
namespace Carry
open Bridge
open Depth (Expr)

def programMatch (L : Layout) (ds : Bindings) (x : E) (u : Expr) : Proof (Same L ds x u) :=
  match ds,u with
  | [],e => do
    let ⟨_,r⟩ ← relate L (fun _ => false) .tm e x
    return ⟨(),.done r⟩
  | (z,y)::rest,.app _ (.lam i (.name a) b) arg => do
    if h : z = a ∧ L.prog i = code (.name z) b ∧ z.utf8ByteSize ≤ L.cap then
      let ⟨_,r⟩ ← relate L (fun _ => false) .tm arg y
      let ⟨_,t⟩ ← programMatch L rest x b
      return ⟨(),by subst_vars;rw [← h.1];exact .more r h.2 t⟩
    else none
  | _,_ => none

def matchesTree (keys : List String) (ds : Bindings) (x : E) (e : Expr) :
    Proof (Aligned ds x e) := do
  let L : Layout := ⟨e.lower.program,inputSize ds x e,fun z => keys.idxOf z+1,
    fun _ => Nat.succ_ne_zero _⟩
  let ⟨_,s⟩ ← programMatch L ds x e
  return ⟨(),L.key,L.pos,s⟩

def allowanceFor (size : Nat) := 8*(size+1)

/-- Check the certificate against the very native tree about to be run. -/
def approved (keys : List String) (ds : Bindings) (x : E) (e : Expr) (d : Nat) (ev : Depth.Evidence) :=
  decide (inputSize ds x e ≤ allowanceFor (parsedSize ds x)) &&
    ((matchesTree keys ds x e).isSome && Depth.check e d ev)

theorem approved_sound {keys ds x e d ev} (ok : approved keys ds x e d ev = true) :
    inputSize ds x e ≤ allowanceFor (parsedSize ds x) ∧ Aligned ds x e ∧ Depth.check e d ev = true := by
  obtain ⟨m,hk⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp hk
  obtain ⟨z,_⟩ := Option.isSome_iff_exists.mp h
  exact ⟨of_decide_eq_true m,z.property,k⟩

def executeChecked (keys : List String) (ds : Bindings) (x : E) (e : Expr) (d : Nat)
    (ev : Depth.Evidence) : Option (Except String E) :=
  if approved keys ds x e d ev then
    some (match Native.Purity.check ds x with
      | .error msg => .error msg
      | .ok () => Native.run ds x)
  else none

def runChecked (keys : List String) (src : String) (e : Expr) (d : Nat)
    (ev : Depth.Evidence) : Option (Except String E) :=
  match Native.Text.parse src with
  | .error _ => none
  | .ok (ds,x) =>
    if inputSize ds x e ≤ allowanceFor src.utf8ByteSize then executeChecked keys ds x e d ev
    else none

/-- No hypothesis about the producer or agreement of two parsers.
    A returned error also pays for all preceding evaluation. -/
theorem checked_transfer {keys src e d ev answer}
    (accept : runChecked keys src e d ev = some answer) :
    Native.evalText src = answer ∧ (countedText src).erase = answer ∧
    ∃ ds x, Native.Text.parse src = .ok (ds,x) ∧ Aligned ds x e ∧
      Depth.check e d ev = true ∧
      Measured (countedText src) (allowanceFor (parsedSize ds x)) d ∧
      Measured (countedText src) (allowanceFor src.utf8ByteSize) d := by
  unfold runChecked at accept
  split at accept
  · contradiction
  rename_i ds x parsed
  split at accept
  case isFalse => contradiction
  rename_i textBound
  unfold executeChecked at accept
  split at accept
  · rename_i h
    obtain ⟨treeLimit,same,ok⟩ := approved_sound h
    cases accept
    rw [Native.evalText,countedText,parsed]
    dsimp only
    cases purity : Native.Purity.check ds x with
    | error msg =>
      have empty : ∀ m, Measured (.error msg) m d :=
        fun _ => ⟨Nat.zero_le _,by simp [Clock.Count.error,trace,results],fun _ => Nat.zero_le _⟩
      exact ⟨rfl,rfl,ds,x,rfl,same,ok,empty _,empty _⟩
    | ok t =>
      cases t
      rw [Native.Flatten.run_plain (Native.Purity.placed_of_check purity) same.ordinary]
      exact ⟨rfl,Clock.eraseRun _ _,ds,x,rfl,same,ok,
        native_measured same ok treeLimit,native_measured same ok textBound⟩
  · contradiction

#print axioms checked_transfer
end Carry
