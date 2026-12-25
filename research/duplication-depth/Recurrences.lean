import Size
namespace Depth.Fibonacci

/-- The simultaneous update in examples/fibonacci.nfj, with arbitrary
    initial integers. A turn adds at most one magnitude bit. -/
def iterate (a b : Int) : Nat → Int × Int
  | 0 => (a,b)
  | n+1 => let p := iterate a b n; (p.2,p.1+p.2)

theorem width (a b : Int) (n : Nat) :
    max (bits (iterate a b n).1) (bits (iterate a b n).2) ≤ max (bits a) (bits b) + n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := bits_add_max (iterate a b n).1 (iterate a b n).2
    rw [iterate]
    dsimp only
    omega
#print axioms width
end Depth.Fibonacci

namespace Depth.Affine

/-- Arbitrary signed inputs for the left fold a := a*x + 1. Each item
    contributes its own width plus one bit, even for a negative seed. -/
theorem width (a : Int) (xs : List Int) :
    bits (xs.foldl (fun y x => y*x + 1) a) ≤ bits a + (xs.map bits).sum + xs.length := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have h := ih (a*x + 1)
    have prod := bits_mul a x
    have sum := bits_add (a*x) 1
    have one : bits 1 ≤ 1 := bits_min (by decide) (by decide)
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,List.length_cons]
    omega
#print axioms width

/-- No bound on the numeric value of a multiplier is needed. Charge the
    width of the actual factor supplied for each item, including duplicates. -/
theorem factor_width {α : Type} (factor : α → Int) (a : Int) (xs : List α) :
    bits (xs.foldl (fun y x => y * factor x + 1) a) ≤
      bits a + (xs.map (fun x => bits (factor x))).sum + xs.length := by
  simpa only [List.foldl_map,List.map_map,Function.comp_def,List.length_map] using
    width a (xs.map factor)

/-- In particular, incrementing each factor costs at most one more bit
    per item. The result is linear in the total binary input length. -/
theorem shifted_width (a : Int) (xs : List Int) :
    bits (xs.foldl (fun y x => y*(x+1)+1) a) ≤ bits a + (xs.map bits).sum + 2*xs.length := by
  have bound : (xs.map (fun x => bits (x+1))).sum ≤ (xs.map bits).sum + xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have add := bits_add x 1
      have one : bits 1 ≤ 1 := bits_min (by decide) (by decide)
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have h := factor_width (fun x => x+1) a xs
  omega
#print axioms factor_width
#print axioms shifted_width
end Depth.Affine

namespace Depth.Scaled

/-- The mixed recurrence in the Scaled kernel example. Doubling and
    adding each cost at most one magnitude bit per turn. -/
def iterate (a b : Int) : Nat → Int × Int
  | 0 => (a,b)
  | n+1 => let p := iterate a b n; (p.2,p.1+p.2*2)

theorem width (a b : Int) (n : Nat) :
    max (bits (iterate a b n).1) (bits (iterate a b n).2) ≤ max (bits a) (bits b) + 2*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have double := bits_add_max (iterate a b n).2 (iterate a b n).2
    have sum := bits_add_max (iterate a b n).1 ((iterate a b n).2+(iterate a b n).2)
    rw [iterate]
    dsimp only
    have twice (x : Int) : x*2 = x+x := by omega
    rw [twice]
    omega
#print axioms width
end Depth.Scaled

namespace Depth.Squaring

def iterate : Nat → Int
  | 0 => 2
  | n+1 => let a := iterate n; a*a

/-- The seed 2 reaches 2^(2^n) after n turns. -/
theorem width (n : Nat) : bits (iterate n) = 2^n+1 := by
  have value : (iterate n).natAbs = 2^(2^n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate,Int.natAbs_mul,ih,← Nat.pow_add,Nat.pow_succ 2 n,Nat.mul_two]
  rw [bits,value,Nat.log2_two_pow]
#print axioms width


/-- The step {[a,x]: a*a} after resolving the two uses of a. -/
def stepCode (i j out : Nat) : Code :=
  ⟨.tuple 2 (.next 0 (.bind [i,j]) (.next 1 (.bind []) .endp)),
    .arith i j [] (.hole i) (.hole j),out⟩

/-- A nonempty accumulator invariant cannot be closed under this step.
    Both operands acquire a copy mark, and multiplication keeps the
    larger rank. Induction would put an arbitrarily deep tag in the port. -/
theorem impossible {c : C} {f a : T} {p : Port} {i j out}
    (ck : copiesOK c) (kind : a.k = .arr) (w : a.w = 2)
    (step : LamOK c (stepCode i j out) f a) (seed : sc 0 ∈ p)
    (feed : C.sub p (c.kid a 0)) (back : C.sub (c.ret f a) p) : False := by
  obtain ⟨_,bind,body,ret⟩ := step
  simp only [stepCode,patOK,List.all_cons,List.all_nil,kind,w,and_self,if_true,
    Bool.and_eq_true,decide_eq_true_eq] at bind
  simp only [stepCode,E.label,valid,Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨⟨⟨_,arith⟩,left⟩,right⟩ := body
  have grow : ∀ t ∈ p, t.h.length < c.d ∧ ∃ u ∈ p, t.h.length < u.h.length := by
    intro t ht
    have use := (bind.1.1 t (feed t ht)).2
    have ci : cp c t i ∧ t.up i ∈ c.kid f i := use _ (.head _)
    have cj : cp c t j ∧ t.up j ∈ c.kid f j := use _ (.tail _ (.head _))
    have m := arith _ (left _ ci.2) _ (right _ cj.2)
    exact ⟨(ck _ ci.1).1,_,back _ (ret _ m.2),by simp [numTag];omega⟩
  have deep (n : Nat) : ∃ t ∈ p, n ≤ t.h.length := by
    induction n with
    | zero => exact ⟨_,seed,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨t,ht,h⟩ := ih
      obtain ⟨u,hu,l⟩ := (grow t ht).2
      exact ⟨u,hu,by omega⟩
  obtain ⟨t,ht,h⟩ := deep c.d
  exact Nat.not_lt_of_le h (grow t ht).1

/-- Arbitrary site numbering, seed width and nonempty item array.
    The product is represented by the rank-preserving arithmetic node. -/
def program (root save op lam out i j pair seed bits items n : Nat) (xs : Expr) : Expr :=
  .app root
    (.app save (.prim op .fold)
      (.lam lam (.tuple 2 (.next 0 (.name "a") (.next 1 (.name "x") .endp)))
        (.arith out (.var i "a") (.var j "a"))))
    (.array pair 2 (.cell 0 (.atom seed bits) (.cell 1 (.array items (n+1) xs) .nil)))

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000
theorem rejected (root save op lam out i j pair seed bits items n : Nat)
    (xs : Expr) (d : Nat) (ev : Evidence) :
    check (program root save op lam out i j pair seed bits items n xs) d ev = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have v := extract h
  unfold verify accept at v
  obtain ⟨_,_,_,ck,a⟩ := of_decide_eq_true v
  let c := ev.table
  let src := (program root save op lam out i j pair seed bits items n xs).lower
  let f : T := ⟨.fold,op,[],0⟩
  let g : T := ⟨.lam,lam,[],(stepCode i j out).body.units⟩
  let q : T := ⟨.arr,pair,[],2⟩
  let t : T := ⟨.arr,items,[],n+1⟩
  change Has c (src.expr.label []) ev.root at a
  simp only [src,program,Expr.lower,Expr.skeleton,Expr.site,E.label,Has,Good,valid,
    Bool.and_eq_true,decide_eq_true_eq] at a
  have call : c.link f g (c.res save []) :=
    a.1.2.1.1 f a.1.2.1.2.1.1 g a.1.2.2.1.1
  have s : FoldStart src.program c f g := of_decide_eq_true (checked ck call.1)
  have top : c.link f.reducer q ev.root := a.1.1 _ (call.2 _ s.2.2.1) q a.2.1.1
  have z : FoldOK c f.reducer q :=
    (of_decide_eq_true (checked ck top.1) : q.k = .arr → q.w = 2 → FoldOK c f.reducer q) rfl rfl
  have mem : t ∈ c.kid q 1 := a.2.2.2.1.2.1.1
  have turn := (z.2 g s.2.2.2.2).2 t mem rfl
  obtain ⟨_,_,_,feed,_,back⟩ := turn.2 0 (List.mem_range.mpr (Nat.succ_pos _))
  have ok := checked ck back.1
  have ty : (t.cb g 0).k = .lam := by simp [t,g,T.cb,T.up,T.atH];split <;> rfl
  have site : (t.cb g 0).site = lam := by simp [t,g,T.cb,T.up,T.atH];split <;> rfl
  change audit src.program c (t.cb g 0) (t.args f.reducer 0) = true at ok
  rw [audit,ty] at ok
  have step : LamOK c (src.program (t.cb g 0).site) (t.cb g 0) (t.args f.reducer 0) :=
    of_decide_eq_true ok
  rw [site] at step
  have eq : src.program lam = stepCode i j out := by
    simp [src,program,Expr.lower,Source.program,Expr.functions,stepCode,Pattern.bind,
      Expr.uses,Expr.skeleton,Expr.site]
  rw [eq] at step
  exact impossible ck.1 rfl rfl step (z.1 _ a.2.2.1.2.1.1) feed back.2
#print axioms rejected
end Depth.Squaring
