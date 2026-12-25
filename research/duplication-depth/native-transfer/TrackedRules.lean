import Dependencies
namespace Carry.Gen.Incremental
open Depth Indexed
/- Each operation records exactly which tables it consulted, including
   reads whose result was empty. The emitted row order is unchanged. -/
def send (p q : Dest) := visit (getPort p) fun z => putRow (q z)
def invoke (f a : T) (p : Dest) :=
  putRow (call f a) <++> send (reply f a) p

/-- Interpret each constructor once, including inactive capture slots.
    Lambda bodies are separate code, activated by a call fact. -/
def walk (h : H) : E → Dest → T → Action
  | .nil,_,_ => idle
  | .hole i,p,_ => send (result i h) p
  | .node t _ fs,p,_ =>
    let z := t.atH h
    let caps := if t.k = .lam then over fs.keys fun i => putRow (capture t.site i) else idle
    putRow (p z) <++> caps <++> walk h fs p z
  | .pair i a b,p,t => walk h a (field t i) t <++> walk h b p t
  | .app i j _ a b,p,t =>
    let l := result i h
    let r := result j h
    let act := visit (getPort l) fun f => visit (getPort r) fun x => invoke f x p
    act <++> walk h a l t <++> walk h b r t
  | .arith i j _ a b,p,t =>
    let l := result i h
    let r := result j h
    let act := visit (getPort l) fun x => visit (getPort r) fun y => putRow (p (numTag h x y))
    act <++> walk h a l t <++> walk h b r t
  | .screen ..,_,_ | .invoke ..,_,_ => idle  -- runtime only

def distribute (f : T) : Pat → Port → Action
  | .bind is,xs => over xs fun a => over is fun i => constQ (dispatchUse f a (1 < is.length) i).rows
  | .endp,_ => idle
  | .tuple w p,xs =>
    idle <++> distribute f p (xs.filter fun a => a.k == .arr && a.w == w)
  | .next i p ps,xs =>
    (thenQ (getCol xs i) (distribute f p)) <++> distribute f ps xs

def copyRow (t : T) (j : Int) :=
  let out := t.up j
  let push := fun (r : Fact) i => putRow (duplicate r.z j) <++> putRow (field out i (r.z.up j))
  if t.k = .lam then
    thenQ (capturesAt t.site) fun has =>
    visit (getGroup (.results t.h)) fun r =>
      if has r.x.site then push r r.x.site else idle
  else visit (getGroup (.children t)) fun r => push r r.index.natAbs

def mergeRow (a b : T) :=
  visit (getGroup (.children b)) fun r =>
    let p := field a r.index.natAbs
    putRow (p r.z) <++> visit (getPort p) fun x =>
      if x.k = K.obj ∧ r.z.k = K.obj then putRow (collision x r.z) else idle

def lookupRow (f a : T) :=
  visit (getGroup (.children f)) fun r =>
    if r.index = 0 then invoke r.z a (reply f a) else putRow (reply f a r.z)

def callbacks (m : Nat) (f a out : T) :=
  visit (getPort (field f 0)) fun g =>
    over (List.range (min a.w m)) fun i =>
      let cp := if 1 < a.w then putRow (duplicate g (-(i:Int)-1)) else idle
      cp <++> visit (getPort (field a i)) fun x => invoke (a.cb g i) x (field out i)

def mapRow (m : Nat) (f a : T) :=
  putRow (reply f a (f.array a.w)) <++> callbacks m f a (f.array a.w)

def filterRow (m : Nat) (f a : T) :=
  let n := min a.w m
  let widths := over (List.range (n+1)) fun w => putRow (reply f a (f.array w))
  let moves := over (List.range n) fun i =>
    over (List.range (i+1)) fun j => over (List.range (n-i)) fun r =>
      send (field (a.up 0) i) (field (f.array (j+1+r)) j)
  widths <++> if 0 < a.w then
    putRow (duplicate a 0) <++> callbacks m f (a.up 0) (f.mask a.w) <++> moves
  else idle

def foldTurn (f a g t : T) (i : Nat) :=
  let p := t.args f i
  let step := send (reply f a) (field p 0) <++> send (field t i) (field p 1) <++>
    invoke (t.cb g i) p (reply f a)
  if 1 < t.w then
    putRow (duplicate f (-(i:Int)-1)) <++> putRow (duplicate g (-(i:Int)-1)) <++> step
  else step

def foldRow (m : Nat) (f a : T) :=
  send (field a 0) (reply f a) <++> visit (getPort (field f 0)) fun g =>
    visit (getPort (field a 1)) fun t =>
      if t.k = K.arr then over (List.range (min t.w m)) (fun i => foldTurn f a g t i) else idle

def applyRow (P : Program) (m : Nat) (f a : T) : Action :=
  let p := reply f a
  match f.k with
  | .lam =>
    let b := P f.site
    let r := result b.out f.h
    distribute f b.pat [a] <++> walk f.h b.body r f <++> send r p
  | .obj => lookupRow f a
  | .map => putRow (p f.part) <++> putRow (field f.part 0 a)
  | .part => if a.k = K.arr then mapRow m f a else idle
  | .fold => putRow (p f.reducer) <++> putRow (field f.reducer 0 a)
  | .reducer => if a.k = K.arr ∧ a.w = 2 then foldRow m f a else idle
  | .filter => putRow (p f.select) <++> putRow (field f.select 0 a)
  | .select => if a.k = K.arr then filterRow m f a else idle
  | .cond => if a.k = K.arr ∧ a.w = 3 then send (field a 1) p <++> send (field a 2) p else idle
  | .merge =>
    if a.k = K.arr ∧ a.w = 2 then
      visit (getPort (field a 0)) fun x => visit (getPort (field a 1)) fun y =>
        if x.k = K.obj ∧ y.k = K.obj then putRow (collision x y) <++> putRow (p x) else idle
    else idle
  | .test => putRow (p (sc f.h.length))
  | _ => idle

def fire (P : Program) (m : Nat) (r : Fact) :=
  match r.rel with
  | .copy => copyRow r.x r.index
  | .merge => mergeRow r.x r.y
  | .call => applyRow P m r.x r.y
  | _ => idle

variable (s : Store)
@[simp] theorem val_visit {α : Type} (q : Op (List α)) (f : α → Action) :
    value s (visit q f) = (value s q).flatMap (fun x => value s (f x)) := by
  rw [visit,val_then,val_over]
@[simp] theorem val_put (r) : value s (putRow r) = (emit r).rows := rfl
@[simp] theorem val_idle : value s idle = skip.rows := rfl
@[simp] theorem val_if (P : Prop) [Decidable P] (a b : Action) :
    value s (if P then a else b) = if P then value s a else value s b := by split <;> rfl
@[simp] theorem rows_if (P : Prop) [Decidable P] (a b : Batch) :
    (if P then a else b).rows = if P then a.rows else b.rows := by split <;> rfl

@[simp] theorem send_eq (p q) : value s (send p q) = (Indexed.send s p q).rows := by
  simp only [send,Indexed.send,val_visit,val_port,val_put,loop_rows]
@[simp] theorem invoke_eq (f a p) : value s (invoke f a p) = (Indexed.invoke s f a p).rows := by
  simp only [invoke,Indexed.invoke,val_append,val_put,send_eq,join_rows]

@[simp] theorem walk_eq (h b p t) : value s (walk h b p t) = (Indexed.walk s h b p t).rows := by
  induction b generalizing p t <;>
    simp only [walk,Indexed.walk,val_append,val_visit,val_over,val_port,val_idle,val_put,
      val_if,rows_if,loop_rows,join_rows,send_eq,invoke_eq, *]

@[simp] theorem distribute_eq (f p ts) :
    value s (distribute f p ts) = (Indexed.distribute s f p ts).rows := by
  induction p generalizing ts <;> simp only [distribute,Indexed.distribute,val_append,
    val_over,val_const,val_idle,val_then,val_col,loop_rows,join_rows, *]

@[simp] theorem copy_eq (t j) : value s (copyRow t j) = (Indexed.copyRow s t j).rows := by
  simp only [copyRow,Indexed.copyRow,val_if,rows_if,val_then,val_captures,val_visit,
    val_group,restricted_rows,val_append,val_put,val_idle,join_rows]

@[simp] theorem merge_eq (a b) : value s (mergeRow a b) = (Indexed.mergeRow s a b).rows := by
  simp only [mergeRow,Indexed.mergeRow,val_if,rows_if,val_visit,val_group,val_port,
    restricted_rows,val_append,val_put,val_idle,join_rows,loop_rows]

@[simp] theorem lookup_eq (f a) :
    value s (lookupRow f a) = (Indexed.lookupRow s f a).rows := by
  simp only [lookupRow,Indexed.lookupRow,val_if,rows_if,val_visit,val_group,
    restricted_rows,val_put,invoke_eq]

@[simp] theorem map_eq (m f a) :
    value s (mapRow m f a) = (Indexed.mapRow s m f a).rows := by
  simp only [mapRow,Indexed.mapRow,callbacks,Indexed.callbacks,val_if,rows_if,val_append,val_visit,val_over,val_port,
    val_idle,val_put,invoke_eq,join_rows,loop_rows]

@[simp] theorem filter_eq (m f a) :
    value s (filterRow m f a) = (Indexed.filterRow s m f a).rows := by
  simp only [filterRow,Indexed.filterRow,callbacks,Indexed.callbacks,val_if,rows_if,val_append,
    val_visit,val_over,val_port,val_idle,val_put,invoke_eq,send_eq,join_rows,loop_rows]

@[simp] theorem fold_eq (m f a) :
    value s (foldRow m f a) = (Indexed.foldRow s m f a).rows := by
  simp only [foldRow,Indexed.foldRow,foldTurn,Indexed.foldTurn,val_if,rows_if,val_append,
    val_visit,val_over,val_port,val_idle,val_put,invoke_eq,send_eq,join_rows,loop_rows]

@[simp] theorem apply_eq (P m f a) :
    value s (applyRow P m f a) = (Indexed.applyRow P m s f a).rows := by
  unfold applyRow Indexed.applyRow
  cases f.k <;> simp only [val_if,rows_if,val_append,val_visit,val_port,val_idle,val_put,
    distribute_eq,walk_eq,send_eq,map_eq,filter_eq,fold_eq,lookup_eq,join_rows,loop_rows]

@[simp] theorem fire_eq (P m r) :
    value s (fire P m r) = (Indexed.fire P m s r).rows := by
  unfold fire Indexed.fire
  cases r.rel <;> simp only [apply_eq,copy_eq,merge_eq,val_idle]

def root (e : Source) := walk [] e.expr (result 0 []) (sc 0)
def jobs (e : Source) (m : Nat) (s : Store) :=
  root e :: (bucket s .active).map (fire e.program m)

theorem jobs_eq (e m) :
    (jobs e m s).flatMap (value s) = (Indexed.rules e m s).rows := by
  simp only [jobs,root,List.flatMap_cons,List.flatMap_map,Function.comp_def,walk_eq,
    fire_eq,Indexed.rules,join_rows,restricted_rows]
#print axioms jobs_eq
end Carry.Gen.Incremental
