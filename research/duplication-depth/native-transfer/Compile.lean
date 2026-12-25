import Match
namespace Carry
open Bridge
open Depth (T H K C Port W Expr Pattern Uses Code sc Checks valid)
inductive Goal where
  | one (p : Port)
  | row (t : T) (i : Nat) (ks : List Nat)
  | fields (t : T) (fb : Fallback)

inductive Work (L : Layout) (c : C) : Goal → E → Nat → Prop where
  | done : At (Val L c) p x m → Work L c (.one p) x m
  | ref : String.utf8ByteSize z ≤ L.cap → At (Val L c) p x m → Work L c (.one p) (.ref z x) m
  | app : (∀ f ∈ q, ∀ a ∈ r, c.link f a p) →
      Work L c (.one q) x m → Work L c (.one r) y n →
      Work L c (.one p) (.ap x y) (1+m+n)
  | bin : Bin op → (∀ f ∈ q, ∀ a ∈ r, Depth.Factor f a ∧ Depth.numTag h f a ∈ p) →
      Work L c (.one q) x m → Work L c (.one r) y n →
      Work L c (.one p) (binary op x y) (1+m+n)
  | neg : (∀ f ∈ q, Depth.numTag h f (sc h.length) ∈ p) →
      Work L c (.one q) x m → Work L c (.one p) (.ap (.fn "neg") x) (1+m)
  | array : t ∈ p → t.k = K.arr → t.w ≤ c.n →
      Work L c (.row t 0 (List.range t.w)) (arr vs) m →
      Work L c (.one p) (arr vs) (W c t.h.length+m)
  | nil : Work L c (.row t i []) .nil 0
  | item : c.allowed t i = true → Work L c (.one (c.kid t i)) x m →
      Work L c (.row t (i+1) ks) xs n →
      Work L c (.row t i (i::ks)) (.cell none x xs) (m+n)
  | obj : t ∈ p → t.k = K.obj → Work L c (.fields t fb) (fields xs) m →
      Work L c (.one p) (table xs fb) (W c t.h.length+m)
  | empty : Work L c (.fields t none) .nil 0
  | fallback : c.allowed t 0 = true → Work L c (.one (c.kid t 0)) (.lam p b) m →
      Work L c (.fields t (some (p,b))) .nil m
  | field : (c.allowed t (L.key k) = true ∧ k.utf8ByteSize ≤ L.cap) → Work L c (.one (c.kid t (L.key k))) x m →
      Work L c (.fields t fb) xs n →
      Work L c (.fields t fb) (.cell (some k) x xs) (m+n)

variable {L : Layout} {c : C} {t f a : T} {x y e v : E} {m n w : Nat}
abbrev Job (L c p) := Work L c (.one p)
theorem widen {p q} (h : Job L c p x m) (s : C.sub p q) : Job L c q x m := by
  cases h with
  | done g => obtain ⟨_,k,v⟩ := g; exact .done ⟨_,s _ k,v⟩
  | ref sz g => obtain ⟨_,k,v⟩ := g; exact .ref sz ⟨_,s _ k,v⟩
  | app l a b => exact .app (fun f hf x hx =>
      ⟨(l f hf x hx).1,fun _ t => s _ ((l f hf x hx).2 _ t)⟩) a b
  | bin op l a b => exact .bin op (fun f hf x hx => (l f hf x hx).imp_right (s _)) a b
  | neg l a => exact .neg (fun f hf => s _ (l f hf)) a
  | array k ty le s' => exact .array (s _ k) ty le s'
  | obj k ty r => exact .obj (s _ k) ty r

def goal (p : Port) (t : T) (z : Depth.E) : Mode → Goal
  | .tm => .one p
  | .items i => .row t i z.keys
  | .fields fb => .fields t fb
def target (p : Port) (t : T) : Mode → Depth.Target
  | .tm => .one p
  | _ => .row t
def ports (c : C) (γ : Depth.Env) (i : Nat) := match γ with
  | none => []
  | some f => c.kid f i

theorem cap_info {ρ : Local} {γ : Depth.Env} {us : Uses} {h : H}
    (s : Slots L (Val L c) ρ (ports c γ) us m)
    (k : valid c γ ((Depth.captures us).label h) (.row t) = true) :
    Slots L (Val L c) ρ (c.kid t) us m ∧ ∀ a ∈ us, c.allowed t a.2 = true := by
  induction us generalizing m with
  | nil => cases s; exact ⟨.nil,by simp⟩
  | cons a us ih =>
    cases s with
    | cons v r =>
      obtain ⟨⟨ha,hv⟩,ht⟩ := Depth.pair_ok.mp k
      have sub : C.sub (ports c γ a.2) (c.kid t a.2) := by
        cases γ with
        | none => simp [C.sub,ports]
        | some => exact of_decide_eq_true hv
      obtain ⟨sr,ok⟩ := ih (r.shift 0) ht
      refine ⟨.cons ?_ (sr.shift 1),by simp [ha]; exact fun _ _ => ok _⟩
      rcases v with ⟨_,l,g⟩|⟨name,y,e,sz,_,l,g⟩
      · exact .inl ⟨_,sub _ l,g⟩
      · exact .inr ⟨name,y,e,sz,_,sub _ l,g⟩

theorem compile {ρ mode u} (e : Shape L ρ mode u x) {h : H} {γ : Depth.Env} {p}
    (s : Slots L (Val L c) ρ (ports c γ) u.uses m)
    (k : valid c γ (u.skeleton.label h) (target p t mode) = true) :
    ∃ n, n ≤ u.skeleton.units * W c h.length + m ∧
    Work L c (goal p t (u.skeleton.label h) mode) x n := by
  induction e generalizing m t p with
  | var =>
    cases γ with
    | none => cases k
    | some f =>
      cases s with
      | cons v r =>
        cases r
        have sub : C.sub (c.kid f _) p := of_decide_eq_true k
        rename_i m
        refine ⟨m,by simp [Expr.skeleton,Depth.E.units],widen (p:=c.kid f _) ?_ sub⟩
        rcases v with g|⟨name,y,h,sz,g⟩
        · exact .done g
        · rw [h]; exact .ref sz g
  | atom sz =>
    obtain ⟨⟨l,_⟩,_⟩ := Depth.node_ok.mp k
    simp only [width,Nat.max_le] at sz
    have := floorChunk L
    refine ⟨_,?_,Work.done ⟨_,l,V.pack (.lit (j:=1) rfl (by decide) (fun _ => by omega)
      (fun _ => by rw [Nat.mul_one];exact Nat.le_trans (digitLe _) (by omega)))⟩⟩
    simp [Depth.T.atH_len,Expr.skeleton,Depth.E.units,Depth.T.pad,sc,Depth.scalar,Nat.add_mul]
    <;> omega
  | @prim op _ i b =>
    obtain ⟨⟨l,_⟩,_⟩ := Depth.node_ok.mp k
    refine ⟨_,?_,Work.done ⟨_,l,V.pack (.prim b rfl)⟩⟩
    simp only [T.atH_len,Expr.skeleton,Depth.E.units,Nat.add_mul,Nat.one_mul]; omega
  | lam hp nd eq sh =>
    obtain ⟨⟨l,_⟩,v⟩ := Depth.node_ok.mp k
    obtain ⟨r,ok⟩ := cap_info s v
    refine ⟨_,?_,Work.done ⟨_,l,V.pack (.lam rfl hp nd eq sh r ok)⟩⟩
    simp only [Expr.skeleton,Depth.E.units,T.pad,if_true,T.atH_len,Nat.add_zero]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simp [T.atH])) _
  | app _ _ ia ib | bin _ _ _ ia ib =>
    obtain ⟨a,b,rfl,s1,s2⟩ := seqAppend s
    simp only [target,Expr.skeleton,Depth.E.label,valid,Bool.and_eq_true,decide_eq_true_eq] at k
    obtain ⟨_,la,ha⟩ := ia (t:=t) s1 k.1.2
    obtain ⟨_,lb,hb⟩ := ib (t:=t) s2 k.2
    have := wpos c h.length
    first
    | refine ⟨_,?_,Work.app k.1.1 ha hb⟩
    | refine ⟨_,?_,Work.bin (by assumption) k.1.1.2 ha hb⟩
    simp only [Expr.skeleton,Depth.E.units,Nat.add_mul,Nat.one_mul]; omega
  | neg _ ia =>
    simp only [target,Expr.skeleton,Depth.E.label,valid,Bool.and_eq_true,decide_eq_true_eq] at k
    simp only [Expr.uses,List.append_nil] at s
    obtain ⟨_,la,ha⟩ := ia (t:=t) s k.1.2
    have := wpos c h.length
    refine ⟨_,?_,Work.neg (h:=h) (fun _ hf => (k.1.1.2 _ hf _ k.2.1.1).2) ha⟩
    simp only [Expr.skeleton,Depth.E.units,Nat.add_mul,Nat.one_mul];omega
  | array _ ih =>
    obtain ⟨⟨l,fit⟩,v⟩ := Depth.node_ok.mp k
    obtain ⟨le,ks⟩ := fit.2 rfl
    obtain ⟨_,b,g⟩ := ih (p:=p) s v
    simp only [goal,ks] at g
    refine ⟨_,?_,Work.array l rfl le g⟩
    simp only [Expr.skeleton,Depth.E.units,T.atH_len,Nat.add_mul,Nat.one_mul];omega
  | obj _ ih =>
    obtain ⟨⟨l,_⟩,v⟩ := Depth.node_ok.mp k
    obtain ⟨_,b,g⟩ := ih (p:=p) s v
    refine ⟨_,?_,Work.obj l rfl g⟩
    simp only [Expr.skeleton,Depth.E.units,T.atH_len,Nat.add_mul,Nat.one_mul];omega
  | nil => exact ⟨_,Nat.zero_le _,.nil⟩
  | empty => exact ⟨_,Nat.zero_le _,.empty⟩
  | item _ _ ia ib | field _ _ _ ia ib =>
    obtain ⟨a,b,rfl,s1,s2⟩ := seqAppend s
    obtain ⟨⟨allow,v⟩,r⟩ := Depth.pair_ok.mp k
    obtain ⟨_,la,ha⟩ := ia (t:=t) s1 v
    obtain ⟨_,lb,hb⟩ := ib (p:=p) s2 r
    first
    | refine ⟨_,?_,Work.item allow ha hb⟩
    | refine ⟨_,?_,Work.field ⟨allow,by assumption⟩ ha hb⟩
    simp only [Expr.skeleton,Depth.E.units,Nat.add_mul];omega
  | fallback _ ih =>
    obtain ⟨⟨allow,v⟩,_⟩ := Depth.pair_ok.mp k
    simp only [Expr.uses,List.append_nil] at s
    obtain ⟨_,la,ha⟩ := ih (t:=t) s v
    exact ⟨_,by simpa [Expr.skeleton,Depth.E.units] using la,Work.fallback allow ha⟩
end Carry
