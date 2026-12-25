import Propagate
namespace Carry.Gen
open Depth
open Depth.Fast (cells codeMass span)
variable {s : DB} {n : Nat}

def scan (n b : Nat) := 1+n*(1+b)
def sendPrice (n : Nat) := scan n 1
def invokePrice (n : Nat) := 1+1+sendPrice n
def joins (n : Nat) := scan n (scan n (invokePrice n))
def rate (n : Nat) := 5+joins n+sendPrice n+scan n (scan n 3)

theorem scan_le {α} {xs : List α} {f : α → Batch} {b} (l : xs.length ≤ n)
    (h : ∀ x, (f x).ticks ≤ b) : (loop xs f).ticks ≤ scan n b :=
  loop_le l (fun x _ => h x)

theorem port_le (h : s.length ≤ n) (p) : (readPort s p).length ≤ n :=
  Nat.le_trans (List.length_filterMap_le _ _) h
theorem send_le (h : s.length ≤ n) (p q) : (send s p q).ticks ≤ sendPrice n :=
  scan_le (port_le h _) (fun _ => Nat.le_refl _)
theorem invoke_le (h : s.length ≤ n) (f a p) : (invoke s f a p).ticks ≤ invokePrice n :=
  Nat.add_le_add_left (send_le h _ _) 2

theorem key_le (a : E) : a.keys.length ≤ cells a := by
  induction a <;> simp only [E.keys,cells,List.length_nil,List.length_cons] <;> omega

@[simp] theorem ticks_join (a b : Batch) : (a <+> b).ticks = 1+a.ticks+b.ticks := rfl
@[simp] theorem ticks_emit (r) : (emit r).ticks = 1 := rfl
@[simp] theorem ticks_skip : skip.ticks = 1 := rfl

theorem pairs_le {p q} {k : T → T → Batch} (l : s.length ≤ n)
    (h : ∀ x y, (k x y).ticks ≤ invokePrice n) :
    (loop (readPort s p) fun x => loop (readPort s q) (k x)).ticks ≤ joins n :=
  scan_le (port_le l _) (fun x => scan_le (port_le l _) (h x))

theorem walk_le (l : s.length ≤ n) (h a p t) (size : cells a ≤ n) :
    (walk s h a p t).ticks ≤ rate n*cells a := by
  induction a generalizing p t with
  | nil | invoke | screen => simp only [walk,ticks_skip,cells,Nat.mul_add,Nat.mul_one];unfold rate;omega
  | hole i =>
    simp only [walk,cells,Nat.mul_one,rate]
    have := send_le l (result i h) p;omega
  | pair i a b ia ib =>
    rw [cells] at size
    have u := ia (field t i) t (by omega)
    have v := ib p t (by omega)
    simp only [walk,ticks_join,cells,Nat.mul_add,Nat.mul_one];have : 1 ≤ rate n := by unfold rate;omega
    omega
  | node z bits fs ih =>
    rw [cells] at size
    have u := ih p (z.atH h) (by omega)
    have r : (loop fs.keys fun i => emit (capture z.site i)).ticks ≤ sendPrice n :=
      scan_le (Nat.le_trans (key_le fs) (by omega : cells fs ≤ n)) (fun _ => Nat.le_refl _)
    simp only [walk,ticks_join,ticks_emit,cells,Nat.mul_add,Nat.mul_one]
    unfold rate at *
    split <;> first | omega | (rw [ticks_skip];omega)
  | app i j g a b ia ib =>
    rw [cells] at size
    have u := ia (result i h) t (by omega)
    have v := ib (result j h) t (by omega)
    have r := pairs_le (p:=result i h) (q:=result j h) l (fun x y => invoke_le l x y p)
    simp only [walk,ticks_join,cells,Nat.mul_add,Nat.mul_one]
    unfold rate at *;omega
  | arith i j g a b ia ib =>
    rw [cells] at size
    have u := ia (result i h) t (by omega)
    have v := ib (result j h) t (by omega)
    have r := pairs_le (p:=result i h) (q:=result j h) (k:=fun x y => emit (p (numTag h x y)))
      l (by intros;simp [invokePrice];omega)
    dsimp only at r
    simp only [walk,ticks_join,cells,Nat.mul_add,Nat.mul_one]
    unfold rate at *;omega

theorem dist_le (l : s.length ≤ n) (f) (p : Pat) (xs : Port) (size : p.raw ≤ n) (u : xs.length ≤ n) :
    (distribute s f p xs).ticks ≤ rate n*p.raw := by
  induction p generalizing xs with
  | bind is =>
    rw [Pat.raw] at size
    have a : (distribute s f (.bind is) xs).ticks ≤ scan n (scan n 3) :=
      scan_le u (fun x => scan_le (by omega : is.length ≤ n) (fun i => by
        unfold dispatchUse;split <;> simp))
    rw [Pat.raw,Nat.mul_add,Nat.mul_one];unfold rate;omega
  | endp => simp [distribute,Pat.raw,rate];omega
  | tuple w p ih =>
    rw [Pat.raw] at size
    have t := ih (xs.filter fun a => a.k == K.arr && a.w == w) (by omega)
      (Nat.le_trans (List.length_filter_le _ _) u)
    simp only [distribute,ticks_join,ticks_skip,Pat.raw,Nat.mul_add,Nat.mul_one]
    unfold rate at *;omega
  | next i p q ia ib =>
    rw [Pat.raw] at size
    have x := ia (project s xs i) (by omega) (Nat.le_trans (List.length_filterMap_le _ _) l)
    have y := ib xs (by omega) u
    simp only [distribute,ticks_join,Pat.raw,Nat.mul_add,Nat.mul_one]
    unfold rate at *;omega

def callbackPrice (n : Nat) := scan n (scan n (2+scan n (invokePrice n)))
def mapPrice (n : Nat) := 2+callbackPrice n
def filterPrice (n : Nat) :=
  1+scan (n+1) 1+(2+(1+callbackPrice n+scan n (scan n (scan n (sendPrice n)))))
def foldPrice (n : Nat) :=
  1+sendPrice n+scan n (scan n (scan n (6+sendPrice n+sendPrice n+invokePrice n)))
def callPrice (n : Nat) :=
  10+rate n*n+2*sendPrice n+scan n (invokePrice n)+mapPrice n+filterPrice n+foldPrice n+scan n (scan n 3)
def firePrice (n : Nat) := callPrice n + scan n 3 + scan n (2+sendPrice n)
def roundPrice (n : Nat) := 1+rate n*n+scan n (firePrice n)

theorem callbacks_le (l : s.length ≤ n) {m} (h : m ≤ n) (f a out) :
    (callbacks s m f a out).ticks ≤ callbackPrice n := by
  apply scan_le (port_le l _)
  intro g
  apply scan_le (by rw [List.length_range];omega)
  intro i
  rw [ticks_join]
  exact Nat.add_le_add (by split <;> simp) (scan_le (port_le l _) (fun x => invoke_le l _ x _))

theorem map_le (l : s.length ≤ n) {m} (h : m ≤ n) (f a) :
    (mapRow s m f a).ticks ≤ mapPrice n :=
  Nat.add_le_add_left (callbacks_le l h _ _ _) 2

theorem filter_le (l : s.length ≤ n) {m} (h : m ≤ n) (f a) :
    (filterRow s m f a).ticks ≤ filterPrice n := by
  simp only [filterRow,filterPrice,ticks_join]
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    apply scan_le (by rw [List.length_range];omega)
    exact fun _ => Nat.le_refl _
  split
  · simp only [ticks_join,ticks_emit]
    apply Nat.add_le_add_left
    apply Nat.add_le_add (Nat.add_le_add_left (callbacks_le l h _ _ _) _)
    apply loop_le (by rw [List.length_range];omega)
    intro i hi
    have := List.mem_range.mp hi
    apply scan_le (by rw [List.length_range];omega)
    intro j
    apply scan_le (by rw [List.length_range];omega)
    exact fun r => send_le l _ _
  · rw [ticks_skip];omega

theorem fold_le (l : s.length ≤ n) {m} (h : m ≤ n) (f a) :
    (foldRow s m f a).ticks ≤ foldPrice n := by
  simp only [foldRow,foldPrice,ticks_join]
  apply Nat.add_le_add (Nat.add_le_add_left (send_le l _ _) _)
  apply scan_le (port_le l _)
  intro g
  apply scan_le (port_le l _)
  intro t
  split
  · apply scan_le (by rw [List.length_range];omega)
    intro i
    have x := send_le l (reply f a) (field (t.args f 0) 0)
    have y := send_le l (field t i) (field (t.args f 0) 1)
    have z := invoke_le l (t.cb g 0) (t.args f 0) (reply f a)
    unfold foldTurn
    dsimp only
    split <;> simp only [ticks_join,ticks_emit] <;> omega
  · rw [ticks_skip];unfold scan;omega

theorem row_le (l : s.length ≤ n) {m} (h : m ≤ n) (pos : 1 ≤ n) (P : Program)
    (code : ∀ i, codeMass (P i) ≤ n) (f a) :
    (applyRow P m s f a).ticks ≤ callPrice n := by
  have send1 := send_le l (field a 1) (reply f a)
  have send2 := send_le l (field a 2) (reply f a)
  have map := map_le l h f a
  have filt := filter_le l h f a
  have fold := fold_le l h f a
  have tab : (lookupRow s f a).ticks ≤ scan n (invokePrice n) := by
    apply scan_le l
    intro r
    split
    · split
      · exact invoke_le l _ _ _
      · simp [invokePrice];omega
    · simp [invokePrice];omega
  have mg : (loop (readPort s (field a 0)) fun x => loop (readPort s (field a 1)) fun y =>
        if x.k = K.obj ∧ y.k = K.obj then emit (collision x y) <+> emit (reply f a x) else skip).ticks
        ≤ scan n (scan n 3) := by
    apply scan_le (port_le l _)
    intro
    apply scan_le (port_le l _)
    intro
    split <;> simp
  unfold applyRow callPrice
  dsimp only
  cases f.k
  case lam =>
    have c := code f.site
    unfold codeMass at c
    have one := dist_le l f (P f.site).pat [a] (by omega) pos
    have two := walk_le l f.h (P f.site).body (result (P f.site).out f.h) f (by omega)
    have third := send_le l (result (P f.site).out f.h) (reply f a)
    have comb := Nat.mul_le_mul_left (rate n) c
    rw [Nat.mul_add] at comb
    simp only [ticks_join];omega
  all_goals simp only [ticks_join,ticks_skip,ticks_emit] <;> first | omega | (split <;> first | omega | (simp only [ticks_skip,ticks_join];omega))

theorem fire_le (l : s.length ≤ n) {m} (h : m ≤ n) (pos : 1 ≤ n) (P : Program)
    (code : ∀ i, codeMass (P i) ≤ n) (r) :
    (fire P m s r).ticks ≤ firePrice n := by
  have cp : (copyRow s r.x r.index).ticks ≤ scan n 3 := by
    apply scan_le l
    intro
    dsimp only
    split <;> split <;> simp
  have mg : (mergeRow s r.x r.y).ticks ≤ scan n (2+sendPrice n) := by
    apply scan_le l
    intro
    split
    · simp only [ticks_join,ticks_emit]
      exact Nat.add_le_add_left (scan_le (port_le l _) (by intro;split <;> simp)) 2
    · rw [ticks_skip];omega
  have k := row_le l h pos P code r.x r.y
  have : 1 ≤ callPrice n := by unfold callPrice;omega
  unfold fire firePrice
  cases r.rel <;> dsimp only <;> first | omega | (rw [ticks_skip];omega)

def room (m d : Nat) := m+capacity m d+envelope m

theorem round_le {m d e} (size : Depth.Fast.span e ≤ m) (v : Valid m d s) :
    (rules e.lower m s).ticks ≤ roundPrice (room m d) := by
  have a := Depth.Fast.mass_le size
  unfold Depth.Fast.total at a
  have q : cells e.skeleton ≤ room m d := by unfold room envelope;omega
  have c (i) : codeMass (e.lower.program i) ≤ room m d := by
    have b := Depth.Fast.entry e.functions i
    unfold room envelope
    exact Nat.le_trans b (by omega)
  have l : s.length ≤ room m d := by have := v.size;unfold room;omega
  have u := walk_le l [] e.skeleton (result 0 []) (sc 0) q
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans u (Nat.mul_le_mul_left _ q)) 1)
    (scan_le l (fire_le l (by unfold room;omega) (by unfold room envelope;omega) _ c))

def inferencePrice (m d) := (capacity m d+1)*(1+roundPrice (room m d))
theorem inference {m e} (d : Nat) (size : Depth.Fast.span e ≤ m) :
    ∃ ys, (saturate m d (rules e.lower m)).1 = some ys ∧ Valid m d ys ∧
      step m d (rules e.lower m) ys = ys ∧
      (saturate m d (rules e.lower m)).2 ≤ inferencePrice m d :=
  saturated (fun _ v => round_le size v)

#print axioms inference
end Carry.Gen
