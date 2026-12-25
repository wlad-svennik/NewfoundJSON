import Polynomial
import Span
import Growth
namespace Hierarchy
open Bridge Phase

/-- Same successful derivations as Bridge.Run. The last index counts the
    rules of the derivation, including the calls in the map and fold spines. -/
inductive T : Phase → E → E → Nat → Prop where
  | literal : T eval (.lit k v) (.lit k v) 1
  | builtin : T eval (.fn op) (.fn op) 1
  | global : T eval t r i → T eval (.ref name t) r (i+1)
  | lambda : T eval (.lam p b) (.lam p b) 1
  | nil : T eval .nil .nil 1
  | cell : T eval x x' i → T eval xs xs' j → T eval (.cell k x xs) (.cell k x' xs') (i+j+1)
  | object : T eval xs ys i → T eval (.obj xs) (.obj ys) (i+1)
  | strict : T eval f f' i → T eval a a' j → T call (.ap f' a') r k →
      T eval (.ap f a) r (i+j+k+1)
  | lazy : op ∈ ["If","And","Or"] → T eval f (.fn op) i →
      T call (.ap (.fn op) (arr xs)) r j → T eval (.ap f (arr xs)) r (i+j+1)
  | beta : bindArgs p a = some bs → T eval (replace (dict bs) b) r i →
      T call (.ap (.lam p b) a) r (i+1)
  | lookup : findLast key xs = some v →
      T call (.ap (.obj (fields xs)) (.lit "str" key)) v 1
  | lookupF : findLast key xs = some v →
      T call (.ap (.cell none (.obj (fields xs)) (.lam p b)) (.lit "str" key)) v 1
  | fallback : keyLookup xs a = none → bindArgs p a = some bs →
      T eval (replace (dict bs) b) r i → T call (.ap (.cell none (.obj (fields xs)) (.lam p b)) a) r (i+1)
  | branchT : T eval c (boolLit true) i → T eval t r j →
      T call (.ap (.fn "If") (arr [c,t,e])) r (i+j+1)
  | branchF : T eval c (boolLit false) i → T eval e r j →
      T call (.ap (.fn "If") (arr [c,t,e])) r (i+j+1)
  | scalar : tags op = .prim → scalarEval op a = .ok (k,v) → T call (.ap (.fn op) a) (.lit k v) 1
  | short : op ∈ ["And","Or"] → flag = (op == "Or") → T eval a (boolLit flag) i →
      T call (.ap (.fn op) (arr [a,b])) (boolLit flag) (i+1)
  | both : op ∈ ["And","Or"] → flag = (op == "And") → T eval a (boolLit flag) i → T eval b (boolLit result) j →
      T call (.ap (.fn op) (arr [a,b])) (boolLit result) (i+j+1)
  | partialFold : callable f = true → T call (.ap (.fn "Fold") f) (.ap (.fn "Fold") f) 1
  | fold : T eval (foldExpr f a xs) v i →
      T call (.ap (.ap (.fn "Fold") f) (arr [a,arr xs])) v (i+1)
  | partialFilter : callable f = true → T call (.ap (.fn "Filter") f) (.ap (.fn "Filter") f) 1
  | filter : T eval (arr (xs.map (E.ap f))) (arr bs) i → Select xs bs ys →
      T call (.ap (.ap (.fn "Filter") f) (arr xs)) (arr ys) (i+1)
  | partialMap : callable f = true → T call (.ap (.fn "Map") f) (.ap (.fn "Map") f) 1
  | map : T eval (arr (xs.map (E.ap f))) (arr ys) i →
      T call (.ap (.ap (.fn "Map") f) (arr xs)) (arr ys) (i+1)
  | merge : T call (.ap (.fn "Merge") (arr [table xs f,table ys g]))
      (deepMerge (depth (fields ys)) xs ys f g) 1

theorem T.erase {p e v i} (t : T p e v i) : Run p e v := by
  induction t <;> solve
    | exact .literal | exact .builtin | exact .lambda | exact .nil | exact .merge
    | apply Run.global; assumption
    | apply Run.object; assumption
    | apply Run.cell <;> assumption
    | exact .strict (by assumption) (by assumption) (by assumption)
    | exact .lazy (by assumption) (by assumption) (by assumption)
    | exact .beta (by assumption) (by assumption)
    | exact .lookup (fb:=none) (by assumption)
    | exact .lookup (fb:=some (_, _)) (by assumption)
    | exact .fallback (by assumption) (by assumption) (by assumption)
    | exact .branchT (by assumption) (by assumption)
    | exact .branchF (by assumption) (by assumption)
    | exact .scalar (by assumption) (by assumption)
    | exact .short (by assumption) (by assumption) (by assumption)
    | exact .both (by assumption) (by assumption) (by assumption) (by assumption)
    | exact .partialFold (by assumption)
    | exact .partialFilter (by assumption)
    | exact .filter (by assumption) (by assumption)
    | exact .partialMap (by assumption)
    | exact .fold (by assumption)
    | exact .map (by assumption)

theorem measure {p e v} (t : Run p e v) : ∃ i, T p e v i := by
  induction t with
  | literal => exact ⟨_,.literal⟩
  | builtin => exact ⟨_,.builtin⟩
  | lambda => exact ⟨_,.lambda⟩
  | nil => exact ⟨_,.nil⟩
  | merge => exact ⟨_,.merge⟩
  | global _ u => obtain ⟨_,r⟩ := u; exact ⟨_,.global r⟩
  | object _ u => obtain ⟨_,r⟩ := u; exact ⟨_,.object r⟩
  | cell _ _ u v => obtain ⟨_,r⟩ := u; obtain ⟨_,s⟩ := v; exact ⟨_,.cell r s⟩
  | strict _ _ _ u v w =>
    obtain ⟨_,r⟩ := u; obtain ⟨_,s⟩ := v; obtain ⟨_,t⟩ := w; exact ⟨_,.strict r s t⟩
  | lazy l _ _ u v => obtain ⟨_,r⟩ := u; obtain ⟨_,s⟩ := v; exact ⟨_,.lazy l r s⟩
  | beta m _ u => obtain ⟨_,r⟩ := u; exact ⟨_,.beta m r⟩
  | @lookup _ _ _ fb m =>
    cases fb with
    | none => exact ⟨_,.lookup m⟩
    | some r => obtain ⟨_,_⟩ := r; exact ⟨_,.lookupF m⟩
  | fallback m n _ u => obtain ⟨_,r⟩ := u; exact ⟨_,.fallback m n r⟩
  | branchT _ _ u v => obtain ⟨_,r⟩ := u; obtain ⟨_,s⟩ := v; exact ⟨_,.branchT r s⟩
  | branchF _ _ u v => obtain ⟨_,r⟩ := u; obtain ⟨_,s⟩ := v; exact ⟨_,.branchF r s⟩
  | scalar m n => exact ⟨_,.scalar m n⟩
  | short m n _ u => obtain ⟨_,r⟩ := u; exact ⟨_,.short m n r⟩
  | both m n _ _ u v => obtain ⟨_,r⟩ := u; obtain ⟨_,s⟩ := v; exact ⟨_,.both m n r s⟩
  | partialFold m => exact ⟨_,.partialFold m⟩
  | partialFilter m => exact ⟨_,.partialFilter m⟩
  | filter _ s u => obtain ⟨_,r⟩ := u; exact ⟨_,.filter r s⟩
  | partialMap m => exact ⟨_,.partialMap m⟩
  | fold _ u => obtain ⟨_,r⟩ := u; exact ⟨_,.fold r⟩
  | map _ u => obtain ⟨_,r⟩ := u; exact ⟨_,.map r⟩

def keyLen : Option String → Nat
  | none => 0
  | some k => k.utf8ByteSize

def sz : E → Nat
  | .cell k x y => sz x + sz y + keyLen k + 1
  | .obj x | .lam _ x | .ref _ x => sz x + 1
  | .ap x y => sz x + sz y + 1
  | .lit k v => k.utf8ByteSize + v.utf8ByteSize + 1
  | .fn _ => 2
  | _ => 1

def ar : E → Nat
  | .cell none _ y => ar y + 1
  | _ => 0

def Narrow (m : Nat) : E → Prop
  | .cell k a b => Narrow m a ∧ Narrow m b ∧ ar (.cell k a b) ≤ m
  | .obj a => Narrow m a
  | _ => True

inductive Value : E → Prop
  | lit : Value (.lit k s)
  | fn : Value (.fn x)
  | lam : Value (.lam p b)
  | nil : Value .nil
  | cell : Value x → Value y → Value (.cell k x y)
  | obj : Value x → Value (.obj x)
  | filter : Value f → Value (.ap (.fn "Filter") f)
  | map : Value f → Value (.ap (.fn "Map") f)
  | fold : Value f → Value (.ap (.fn "Fold") f)

theorem partial_inv {op f v w} (h : op = "Map" ∨ op = "Fold" ∨ op = "Filter")
    (t : T call (.ap (.fn op) f) v w) : v = .ap (.fn op) f ∧ w = 1 := by
  cases t <;> rcases h with h|h|h <;> simp_all [tags]

theorem Value.again {e v w} (h : Value e) (t : T eval e v w) : v = e ∧ w ≤ sz e := by
  induction h generalizing v w with
  | lit | fn | lam | nil => cases t <;> simp [sz]
  | obj _ i =>
    cases t with
    | object u => obtain ⟨rfl,a⟩ := i u; exact ⟨rfl,by simp only [sz]; omega⟩
  | cell _ _ i j =>
    cases t with
    | cell u v =>
      obtain ⟨rfl,a⟩ := i u; obtain ⟨rfl,b⟩ := j v
      exact ⟨rfl,by simp only [sz]; omega⟩
  | map _ i | fold _ i | filter _ i =>
    cases t with
    | lazy l u => cases u; simp at l
    | strict u v r =>
      cases u
      obtain ⟨rfl,a⟩ := i v
      obtain ⟨rfl,rfl⟩ := partial_inv (by simp) r
      exact ⟨rfl,by simp only [sz]; omega⟩

end Hierarchy
