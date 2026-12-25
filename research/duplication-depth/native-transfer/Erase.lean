import Top
namespace Clock
open Bridge
open Count (erase)
variable {α β : Type}
@[simp] theorem erase_add (k : List E) (r : Count α) : (Count.add k r).erase = r.erase := by
  cases r <;> rfl

@[simp] theorem erase_bind (r : Count α) (f : α → Count β) :
    erase (r >>= f) = (erase r >>= fun x => erase (f x)) := by
  cases r with
  | fail => rfl
  | done n a => exact erase_add n (f a)

@[simp] theorem erase_ret (x : α) : (pure x : Count α).erase = .ok x := rfl
@[simp] theorem erase_ok (x : α) : (Count.ok x).erase = .ok x := rfl
@[simp] theorem erase_error (s : String) : (Count.error (α:=α) s).erase = .error s := rfl

theorem eraseWalk {f all} {go : ∀ x, x ∈ all → Result (f x)}
    {ng : ∀ x, x ∈ all → Native.Result (f x)}
    (ih : ∀ z h, (go z h).erase = ng z h) xs acc sub inv :
    erase (walk f go xs acc sub inv) = Native.walk f ng xs acc sub inv := by
  induction xs generalizing acc with
  | nil => rfl
  | cons y ys hi =>
    rw [walk,Native.walk,erase_bind,ih]
    congr 1
    funext z
    cases z
    exact hi _ _ _

@[simp] theorem eraseItems {f xs} {go : ∀ x, x ∈ xs → Result (f x)}
    {ng : ∀ x, x ∈ xs → Native.Result (f x)}
    (ih : ∀ z h, (go z h).erase = ng z h) :
    erase (mapItems f xs go) = Native.mapItems f xs ng := eraseWalk ih _ _ _ _

variable {x y : E}
abbrev pair {t} (go : Child t) (ng : Native.Child t) := ∀ z h, (go z h).erase = ng z h
abbrev pairN {f a} (go : Next f a) (ng : Native.Next f a) := ∀ z h, (go z h).erase = ng z h

theorem eraseArray {xs} {go : Child (arr xs)} {ng : Native.Child (arr xs)} (ih : pair go ng) :
    erase (plainArray xs go) = Native.plainArray xs ng := by
  rw [plainArray,Native.plainArray,erase_bind,
    eraseItems (f:=id) (ng:=fun x h => ng x (.arrayItem h)) (fun _ h => ih _ (.arrayItem h))]
  rfl

theorem eraseBool (r : Result x) : erase (readBool r) = Native.readBool r.erase := by
  rw [readBool,Native.readBool,erase_bind]
  congr 1; funext z
  split <;> try rfl
  split
  · rename_i h l r;exact False.elim (l h rfl)
  · rename_i h l r;exact False.elim (r h rfl)
  · rfl

theorem eraseChoose {z} {go : Next (.fn "If") (arr [x,y,z])}
    {ng : Native.Next (.fn "If") (arr [x,y,z])} (ih : pairN go ng) :
    erase (choose x y z go) = Native.choose x y z ng := by
  rw [choose,Native.choose,erase_bind,eraseBool,ih]
  congr 1; funext v
  split <;> rw [erase_bind,ih] <;> rfl

theorem eraseLogic {o hop} {go : Next (.fn o) (arr [x,y])}
    {ng : Native.Next (.fn o) (arr [x,y])} (ih : pairN go ng) :
    erase (logic o hop x y go) = Native.logic o hop x y ng := by
  rw [logic,Native.logic,erase_bind,eraseBool,ih]
  congr 1; funext v; cases v
  dsimp only
  split
  · rfl
  · rw [erase_bind,eraseBool,ih];rfl
end Clock
