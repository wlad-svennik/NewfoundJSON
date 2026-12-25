import FactIndex
namespace Carry.Gen.Indexed
open Depth
/- Only the read side changes. A round sees a single immutable snapshot.
   Joins always write into the same destinations as the list rules. -/
def send (s : Store) (p q : Dest) := loop (port s p) fun z => emit (q z)
def invoke (s : Store) (f a : T) (p : Dest) :=
  emit (call f a) <+> send s (reply f a) p

/-- Interpret each constructor once, including inactive capture slots.
    Lambda bodies are separate code, activated by a call fact. -/
def walk (s : Store) (h : H) : E → Dest → T → Batch
  | .nil,_,_ => skip
  | .hole i,p,_ => send s (result i h) p
  | .node t _ fs,p,_ =>
    let z := t.atH h
    let caps := if t.k = .lam then loop fs.keys fun i => emit (capture t.site i) else skip
    emit (p z) <+> caps <+> walk s h fs p z
  | .pair i a b,p,t => walk s h a (field t i) t <+> walk s h b p t
  | .app i j _ a b,p,t =>
    let l := result i h
    let r := result j h
    let act := loop (port s l) fun f => loop (port s r) fun x => invoke s f x p
    act <+> walk s h a l t <+> walk s h b r t
  | .arith i j _ a b,p,t =>
    let l := result i h
    let r := result j h
    let act := loop (port s l) fun x => loop (port s r) fun y => emit (p (numTag h x y))
    act <+> walk s h a l t <+> walk s h b r t
  | .screen ..,_,_ | .invoke ..,_,_ => skip  -- runtime only

def distribute (s : Store) (f : T) : Pat → Port → Batch
  | .bind is,xs => loop xs fun a => loop is (dispatchUse f a (1 < is.length))
  | .endp,_ => skip
  | .tuple w p,xs =>
    skip <+> distribute s f p (xs.filter fun a => a.k == .arr && a.w == w)
  | .next i p ps,xs =>
    distribute s f p (project s xs i) <+> distribute s f ps xs

@[simp] theorem distribute_eq (xs f p ts) :
    distribute (build xs) f p ts = Gen.distribute xs f p ts := by
  induction p generalizing ts <;> simp only [distribute,Gen.distribute,project_eq, *]

def copyRow (s : Store) (t : T) (j : Int) :=
  let out := t.up j
  let push := fun (r : Fact) i => emit (duplicate r.z j) <+> emit (field out i (r.z.up j))
  if t.k = .lam then
    restricted s (.results t.h) fun r =>
      if s.seen.contains (capture t.site r.x.site) then push r r.x.site else skip
  else restricted s (.children t) fun r => push r r.index.natAbs

def mergeRow (s : Store) (a b : T) :=
  restricted s (.children b) fun r =>
    let p := field a r.index.natAbs
    emit (p r.z) <+> loop (port s p) fun x =>
      if x.k = K.obj ∧ r.z.k = K.obj then emit (collision x r.z) else skip

def lookupRow (s : Store) (f a : T) :=
  restricted s (.children f) fun r =>
    if r.index = 0 then invoke s r.z a (reply f a) else emit (reply f a r.z)

def callbacks (s : Store) (m : Nat) (f a out : T) :=
  loop (port s (field f 0)) fun g =>
    loop (List.range (min a.w m)) fun i =>
      let cp := if 1 < a.w then emit (duplicate g (-(i:Int)-1)) else skip
      cp <+> loop (port s (field a i)) fun x => invoke s (a.cb g i) x (field out i)

def mapRow (s : Store) (m : Nat) (f a : T) :=
  emit (reply f a (f.array a.w)) <+> callbacks s m f a (f.array a.w)

def filterRow (s : Store) (m : Nat) (f a : T) :=
  let n := min a.w m
  let widths := loop (List.range (n+1)) fun w => emit (reply f a (f.array w))
  let moves := loop (List.range n) fun i =>
    loop (List.range (i+1)) fun j => loop (List.range (n-i)) fun r =>
      send s (field (a.up 0) i) (field (f.array (j+1+r)) j)
  widths <+> if 0 < a.w then
    emit (duplicate a 0) <+> callbacks s m f (a.up 0) (f.mask a.w) <+> moves
  else skip

def foldTurn (s : Store) (f a g t : T) (i : Nat) :=
  let p := t.args f i
  let step := send s (reply f a) (field p 0) <+> send s (field t i) (field p 1) <+>
    invoke s (t.cb g i) p (reply f a)
  if 1 < t.w then
    emit (duplicate f (-(i:Int)-1)) <+> emit (duplicate g (-(i:Int)-1)) <+> step
  else step

def foldRow (s : Store) (m : Nat) (f a : T) :=
  send s (field a 0) (reply f a) <+> loop (port s (field f 0)) fun g =>
    loop (port s (field a 1)) fun t =>
      if t.k = K.arr then loop (List.range (min t.w m)) (fun i => foldTurn s f a g t i) else skip

def applyRow (P : Program) (m : Nat) (s : Store) (f a : T) : Batch :=
  let p := reply f a
  match f.k with
  | .lam =>
    let b := P f.site
    let r := result b.out f.h
    distribute s f b.pat [a] <+> walk s f.h b.body r f <+> send s r p
  | .obj => lookupRow s f a
  | .map => emit (p f.part) <+> emit (field f.part 0 a)
  | .part => if a.k = K.arr then mapRow s m f a else skip
  | .fold => emit (p f.reducer) <+> emit (field f.reducer 0 a)
  | .reducer => if a.k = K.arr ∧ a.w = 2 then foldRow s m f a else skip
  | .filter => emit (p f.select) <+> emit (field f.select 0 a)
  | .select => if a.k = K.arr then filterRow s m f a else skip
  | .cond => if a.k = K.arr ∧ a.w = 3 then send s (field a 1) p <+> send s (field a 2) p else skip
  | .merge =>
    if a.k = K.arr ∧ a.w = 2 then
      loop (port s (field a 0)) fun x => loop (port s (field a 1)) fun y =>
        if x.k = K.obj ∧ y.k = K.obj then emit (collision x y) <+> emit (p x) else skip
    else skip
  | .test => emit (p (sc f.h.length))
  | _ => skip

def fire (P : Program) (m : Nat) (s : Store) (r : Fact) :=
  match r.rel with
  | .copy => copyRow s r.x r.index
  | .merge => mergeRow s r.x r.y
  | .call => applyRow P m s r.x r.y
  | _ => skip

def rules (e : Source) (m : Nat) (s : Store) :=
  walk s [] e.expr (result 0 []) (sc 0) <+> restricted s .active (fire e.program m s)
variable (xs : DB)

@[simp] theorem invoke_eq (f a p) : invoke (build xs) f a p = Gen.invoke xs f a p := by
  simp only [invoke,Gen.invoke,send,Gen.send,reply_port]

@[simp] theorem walk_eq (h b p t) : walk (build xs) h b p t = Gen.walk xs h b p t := by
  induction b generalizing p t <;>
    simp only [walk,Gen.walk,send,Gen.send,invoke_eq,result_port, *]

theorem is_child (r : Fact) (t : T) : group r = .children t ↔ r.rel = .kid ∧ r.x = t := by
  unfold group;cases r.rel <;> simp
theorem is_res (r : Fact) (h : H) : group r = .results h ↔ r.rel = .res ∧ r.x.h = h := by
  unfold group;cases r.rel <;> simp

@[simp] theorem copy_eq (t j) : copyRow (build xs) t j = Gen.copyRow xs t j := by
  by_cases lam : t.k = .lam
  · simp only [copyRow,Gen.copyRow,if_pos lam,restricted_eq,seen_build,List.contains_iff_mem]
    congr 1
    funext r
    simp only [is_res]
    by_cases u : r.rel = .res <;> by_cases v : r.x.h = t.h <;> simp [u,v]
  · simp only [copyRow,Gen.copyRow,if_neg lam,restricted_eq,is_child]

@[simp] theorem merge_eq (a b) : mergeRow (build xs) a b = Gen.mergeRow xs a b := by
  simp only [mergeRow,Gen.mergeRow,restricted_eq,is_child,field_port]

@[simp] theorem lookup_eq (f a) : lookupRow (build xs) f a = Gen.lookupRow xs f a := by
  simp only [lookupRow,Gen.lookupRow,restricted_eq,is_child,invoke_eq]

@[simp] theorem map_eq (m f a) : mapRow (build xs) m f a = Gen.mapRow xs m f a := by
  simp only [mapRow,Gen.mapRow,callbacks,Gen.callbacks,field_port,invoke_eq]

@[simp] theorem filter_eq (m f a) : filterRow (build xs) m f a = Gen.filterRow xs m f a := by
  simp only [filterRow,Gen.filterRow,callbacks,Gen.callbacks,field_port,invoke_eq,send,Gen.send]

@[simp] theorem fold_eq (m f a) : foldRow (build xs) m f a = Gen.foldRow xs m f a := by
  simp only [foldRow,Gen.foldRow,foldTurn,Gen.foldTurn,field_port,reply_port,invoke_eq,send,Gen.send]

@[simp] theorem apply_eq (P m f a) :
    applyRow P m (build xs) f a = Gen.applyRow P m xs f a := by
  simp only [applyRow,Gen.applyRow,distribute_eq,walk_eq,lookup_eq,map_eq,filter_eq,fold_eq,
    send,Gen.send,result_port,field_port]
  cases f.k <;> rfl

@[simp] theorem rules_eq (e m) : rules e m (build xs) = Gen.rules e m xs := by
  simp only [rules,Gen.rules,walk_eq,restricted_eq]
  congr 2
  funext r
  unfold group fire Gen.fire
  cases r.rel <;> simp [copy_eq,merge_eq,apply_eq]

#print axioms rules_eq
end Carry.Gen.Indexed
