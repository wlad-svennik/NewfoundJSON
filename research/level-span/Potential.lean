/- The logical relation separates the size of a value, the information
   stored in its fields, and what happens when a function is called. Ready
   also covers a lazy operator selecting individual pieces of its argument. -/
import Trace
namespace Hierarchy
open Bridge Phase

def Below : (i : Nat) → D i → D i → Prop
  | 0, a,b => Nat.le a b
  | j+1, a,b => ∀ x : D j, Below j (a x) (b x)

namespace Below
variable {i : Nat} {a b c : D i}

theorem refl (a : D i) : Below i a a := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ j ih => exact fun x => ih _

theorem trans (p : Below i a b) (q : Below i b c) : Below i a c := by
  induction i with
  | zero => exact Nat.le_trans p q
  | succ j ih => exact fun x => ih (p x) (q x)

theorem read_le (p : Below i a b) : read i a ≤ read i b := by
  induction i with
  | zero => exact p
  | succ j ih => exact ih (p (K j 0))

theorem left (i) (a b : D i) : Below i a (plus i a b) := by
  induction i with
  | zero => exact Nat.le_add_right _ _
  | succ j ih => exact fun x => ih _ _

theorem right (i) (a b : D i) : Below i b (plus i a b) := by
  induction i with
  | zero => exact Nat.le_add_left _ _
  | succ j ih => exact fun x => ih _ _

theorem const {x y} (l : x ≤ y) (i) : Below i (K i x) (K i y) := by
  induction i with
  | zero => exact l
  | succ _ ih => exact fun _ => ih
end Below

/-- All entries of a tuple live at the same level. The fields of an
    object live one level down. A fallback is a separate lambda. -/
def Walk (obj act : E → Prop) : E → Prop
  | .cell _ x y => Walk obj act x ∧ Walk obj act y
  | .obj x => obj x
  | e@(.fn _) | e@(.ap ..) | e@(.lam ..) => act e
  | _ => True

theorem walk_mono {o f p q : E → Prop} (l : ∀ x, o x → p x) (r : ∀ x, f x → q x)
    {v} (w : Walk o f v) : Walk p q v := by
  induction v <;> simp only [Walk] at *
  case cell i j => exact ⟨i w.1,j w.2⟩
  all_goals first | exact trivial | exact l _ w | exact r _ w

structure Pack (m s : Nat) (P : E → Prop) (e : E) : Prop where
  size : sz e ≤ s
  narrow : Narrow m e
  value : Value e
  info : P e

def Acts (m j : Nat) (P : D j → E → Prop) (F : D (j+1)) (e : E) : Prop :=
  ∀ {x v w} (a : D j), Pack m (read j a) (P a) x → Limited m call (.ap e x) v w →
    Pack m (read j (F a)) (P (F a)) v ∧ w ≤ read j (F a)

def Info (m : Nat) : (i : Nat) → D i → E → Prop
  | 0, _ => fun _ => True
  | j+1, f => Walk (Info m j (f (K j 0))) (Acts m j (Info m j) f)

abbrev V (m i : Nat) (a : D i) := Pack m (read i a) (Info m i a)

variable {m i : Nat} {a b : D i} {x y e v : E} {k : Option String}

theorem info_mono (h : Below i a b) (r : Info m i a e) : Info m i b e := by
  induction i generalizing e with
  | zero => trivial
  | succ j ih =>
    rw [Info] at r ⊢
    refine walk_mono (fun _ => ih (h _)) ?_ r
    intro u act s t w q g z
    obtain ⟨d,l⟩ := act q g z
    have hh := Below.read_le (h q)
    exact ⟨⟨Nat.le_trans d.size hh,d.narrow,d.value,ih (h q) d.info⟩,Nat.le_trans l hh⟩

theorem grow (r : V m i a e) (h : Below i a b) : V m i b e :=
  ⟨Nat.le_trans r.size h.read_le,r.narrow,r.value,info_mono h r.info⟩

theorem val_head (r : V m i a (.cell k x y)) : V m i a x := by
  have u := r.size
  have b := r.narrow
  have w := r.value
  rw [sz] at u; rw [Narrow] at b
  cases w with
  | cell l _ =>
    refine ⟨by omega,b.1,l,?_⟩
    have v := r.info
    cases i with
    | zero => trivial
    | succ i => rw [Info,Walk] at v; exact v.1

theorem val_tail (r : V m i a (.cell k x y)) : V m i a y := by
  have u := r.size
  have b := r.narrow
  have w := r.value
  rw [sz] at u; rw [Narrow] at b
  cases w with
  | cell _ l =>
    refine ⟨by omega,b.2.1,l,?_⟩
    have v := r.info
    cases i with
    | zero => trivial
    | succ i => rw [Info,Walk] at v; exact v.2

theorem cell_val (l : V m i a x) (r : V m i a y) (len : ar (.cell k x y) ≤ m)
    (z : sz (.cell k x y) ≤ read i a) : V m i a (.cell k x y) := by
  refine ⟨z,?_,.cell l.value r.value,?_⟩
  · rw [Narrow]; exact ⟨l.narrow,r.narrow,len⟩
  · cases i with
    | zero => trivial
    | succ i => rw [Info,Walk]; exact ⟨l.info,r.info⟩

theorem val_fields {F : D (i+1)} (r : V m (i+1) F (.obj x)) : V m i (F (K i 0)) x := by
  have u := r.size; rw [sz, read] at u
  have w := r.value
  cases w
  have g := r.info; rw [Info,Walk] at g
  exact ⟨by omega,by simpa only [Narrow] using r.narrow,by assumption,g⟩

theorem pure_val (p : pureJSON v = true) : Value v := by
  induction v <;> simp [pureJSON] at p
  case cell l r => exact .cell (l p.1) (r p.2)
  case obj l => exact .obj (l p)
  all_goals constructor

theorem pure_info (p : pureJSON v = true) (i s : Nat) : Info m i (K i s) v := by
  induction v generalizing i <;> simp [pureJSON] at p
  case cell l r =>
    cases i with
    | zero => trivial
    | succ i => rw [Info,Walk]; exact ⟨l p.1 (i+1),r p.2 (i+1)⟩
  case obj l =>
    cases i with
    | zero => trivial
    | succ i => rw [Info,Walk]; exact l p _
  all_goals cases i <;> trivial

theorem from_data {s} (p : pureJSON v = true) (w : Narrow m v) (z : sz v ≤ s) (i) :
    V m i (K i s) v :=
  ⟨by simpa using z,w,pure_val p,pure_info p i s⟩

def Result (m i : Nat) (a : D i) (e : E) :=
  ∀ {v w}, Limited m eval e v w → V m i a v ∧ w ≤ read i a

/-- Keep the component estimates for a syntactic argument of a lazy call. -/
def Parts (P : E → Prop) : E → Prop
  | e@(.cell _ x y) => P e ∧ Parts P x ∧ Parts P y
  | e => P e

theorem parts_root {P : E → Prop} (p : Parts P e) : P e := by
  cases e <;> simp only [Parts] at p <;> first | exact p | exact p.1

def Ready (m i : Nat) (a : D i) (e : E) :=
  sz e ≤ read i a ∧ Parts (Result m i a) e

theorem parts_mono (l : Below i a b) (p : Parts (Result m i a) e) :
    Parts (Result m i b) e := by
  have f : ∀ e, Result m i a e → Result m i b e := by
    intro u t v w r
    exact ⟨grow (t r).1 l,Nat.le_trans (t r).2 l.read_le⟩
  induction e <;> simp only [Parts] at p ⊢
  case cell j k => exact ⟨f _ p.1,j p.2.1,k p.2.2⟩
  all_goals exact fun {_ _} z => f _ (fun {_ _} t => p t) z

theorem val_parts (h : V m i a e) : Parts (Result m i a) e := by
  have f : ∀ x, V m i a x → Result m i a x := by
    intro x r v w t
    obtain ⟨rfl,l⟩ := r.value.again t
    exact ⟨r,Nat.le_trans l r.size⟩
  induction e <;> simp only [Parts]
  case cell j k => exact ⟨f _ h,j (val_head h),k (val_tail h)⟩
  all_goals exact fun {_ _} z => f _ h z

theorem val_ready (h : V m i a e) : Ready m i a e := ⟨h.size,val_parts h⟩

def bump (i : Nat) (a : D i) (s : Nat) := plus i a (K i s)

@[simp] theorem bump_num (i a s) : read i (bump i a s) = read i a + s := by
  simp [bump]

theorem raise (a : D i) (s) : Below i a (bump i a s) := Below.left ..

theorem grow_ready (u : Ready m i a e) (l : Below i a b) : Ready m i b e :=
  ⟨Nat.le_trans u.1 l.read_le,parts_mono l u.2⟩

theorem field_get {F : D (i+1)} {xs key} (a : V m (i+1) F (.obj (fields xs)))
    (r : findLast key xs = some v) : V m i (F (K i 0)) v := by
  have h := val_fields a
  have u := find_mem r
  clear r a
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.mem_cons] at u
    rcases u with u|u
    · subst z; exact val_head h
    · exact ih (val_tail h) u

def invoke (j) (f : D (j+1)) (a : D j) :=
  bump j (plus j (f a) (f (K j 0))) 1

theorem acts_on {f x v w} {F : D (i+1)}
    (q : Acts m i (Info m i) F f) (r : V m i a x)
    (t : Limited m call (.ap f x) v w) :
    V m i (invoke i F a) v ∧ w ≤ read i (invoke i F a) := by
  obtain ⟨u,l⟩ := q a r t
  have p : Below i (F a) (invoke i F a) := (Below.left ..).trans (raise ..)
  exact ⟨grow u p,Nat.le_trans l p.read_le⟩

theorem invoke_ok {f x v w} {F : D (i+1)} (q : V m (i+1) F f) (r : V m i a x)
    (t : Limited m call (.ap f x) v w) :
    V m i (invoke i F a) v ∧ w ≤ read i (invoke i F a) := by
  have action := q.info; rw [Info] at action
  cases t with
  | lookup l =>
    exact ⟨grow (field_get q l) ((Below.right ..).trans (raise ..)),by simp [invoke]⟩
  | lookupF l =>
    exact ⟨grow (field_get (val_head q) l) ((Below.right ..).trans (raise ..)),by simp [invoke]⟩
  | fallback _ b u =>
    rw [Walk,Walk] at action
    exact acts_on action.2 r (.beta b u)
  | beta b u => rw [Walk] at action; exact acts_on action r (.beta b u)
  | scalar p h => rw [Walk] at action; exact acts_on action r (.scalar p h)
  | branchT c u => rw [Walk] at action; exact acts_on action r (.branchT c u)
  | branchF c u => rw [Walk] at action; exact acts_on action r (.branchF c u)
  | short l h u => rw [Walk] at action; exact acts_on action r (.short l h u)
  | both l h u v => rw [Walk] at action; exact acts_on action r (.both l h u v)
  | partialFold v => rw [Walk] at action; exact acts_on action r (.partialFold v)
  | partialFilter v => rw [Walk] at action; exact acts_on action r (.partialFilter v)
  | filter t s => rw [Walk] at action; exact acts_on action r (.filter t s)
  | partialMap v => rw [Walk] at action; exact acts_on action r (.partialMap v)
  | fold v => rw [Walk] at action; exact acts_on action r (.fold v)
  | map v => rw [Walk] at action; exact acts_on action r (.map v)
  | merge => rw [Walk] at action; exact acts_on action r .merge
  | keys l => rw [Walk] at action; exact acts_on action r (.keys l)
  | join h => rw [Walk] at action; exact acts_on action r (.join h)

/-- Use component bounds directly when a lazy branch avoids evaluating
    the entire argument. -/
theorem lazy_ok {op x v w} (l : op ∈ ["If","And","Or"])
    (p : Parts (Result m i a) x) (t : Limited m call (.ap (.fn op) x) v w) :
    V m i a v ∧ w ≤ read i a + read i a + 1 := by
  cases t with
  | scalar u s =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · contradiction
    all_goals unfold scalarEval at s; split at s <;> simp_all [tags]
    all_goals
      simp only [Num.calculate,bind,Except.bind,pure,Except.pure] at s
      split at s <;> first | contradiction | skip
      split at s <;> first | contradiction | skip
      split at s <;> first | contradiction | skip
  | branchT c r =>
    simp only [arr,List.foldr,Parts] at p
    have b := (parts_root p.2.1 c).2
    have d := parts_root p.2.2.2.1 r
    exact ⟨d.1, Nat.succ_le_succ (Nat.add_le_add b d.2)⟩
  | branchF c r =>
    simp only [arr,List.foldr,Parts] at p
    have b := (parts_root p.2.1 c).2
    have d := parts_root p.2.2.2.2.2.1 r
    exact ⟨d.1,Nat.succ_le_succ (Nat.add_le_add b d.2)⟩
  | short _ _ r =>
    simp only [arr,List.foldr,Parts] at p
    obtain ⟨u,h⟩ := parts_root p.2.1 r
    exact ⟨u,by omega⟩
  | both _ _ c r =>
    simp only [arr,List.foldr,Parts] at p
    have b := (parts_root p.2.1 c).2
    have d := parts_root p.2.2.2.1 r
    exact ⟨d.1,Nat.succ_le_succ (Nat.add_le_add b d.2)⟩
  | partialMap | partialFilter | partialFold | merge | keys | join => simp at l

end Hierarchy
