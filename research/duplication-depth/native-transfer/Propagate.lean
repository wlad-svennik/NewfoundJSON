import Saturate
namespace Carry.Gen
open Depth

def reg (i : Nat) (h : H := []) : T := ⟨.scalar,i,h,0⟩
def result (i : Nat) (h : H) (z : T) : Fact := ⟨.res,reg i h,sc 0,z,0⟩
def field (t : T) (i : Nat) (z : T) : Fact :=
  if t.k = .lam then result i t.h z else ⟨.kid,t,sc 0,z,i⟩
def reply (f a z : T) : Fact := ⟨.ret,f,a,z,0⟩
def call (f a : T) : Fact := ⟨.call,f,a,sc 0,0⟩
def duplicate (t : T) (j : Int) : Fact := ⟨.copy,t,sc 0,sc 0,j⟩
def collision (a b : T) : Fact := ⟨.merge,a,b,sc 0,0⟩
def capture (site i : Nat) : Fact := ⟨.capture,reg site,sc 0,sc 0,i⟩

abbrev Dest := T → Fact
def readPort (s : DB) (p : Dest) : Port :=
  s.filterMap fun r => if r = p r.z then some r.z else none
def send (s : DB) (p q : Dest) := loop (readPort s p) fun z => emit (q z)
def invoke (s : DB) (f a : T) (p : Dest) :=
  emit (call f a) <+> send s (reply f a) p

/-- Interpret each constructor once, including inactive capture slots.
    Lambda bodies are separate code, activated by a call fact. -/
def walk (s : DB) (h : H) : E → Dest → T → Batch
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
    let act := loop (readPort s l) fun f => loop (readPort s r) fun x => invoke s f x p
    act <+> walk s h a l t <+> walk s h b r t
  | .arith i j _ a b,p,t =>
    let l := result i h
    let r := result j h
    let act := loop (readPort s l) fun x => loop (readPort s r) fun y => emit (p (numTag h x y))
    act <+> walk s h a l t <+> walk s h b r t
  | .screen ..,_,_ | .invoke ..,_,_ => skip  -- runtime only

def dispatchUse (f a : T) (many : Bool) (i : Nat) :=
  if many then emit (duplicate a i) <+> emit (field f i (a.up i))
  else emit (field f i a)

/-- Filter the database once per child, without expanding all paths
    through the possible tags of its ancestors. -/
def project (s : DB) (xs : Port) (i : Nat) : Port :=
  s.filterMap fun r =>
    if r.rel = .kid ∧ r.index = (i:Int) ∧ r.x ∈ xs then some r.z else none

def distribute (s : DB) (f : T) : Pat → Port → Batch
  | .bind is,xs => loop xs fun a => loop is (dispatchUse f a (1 < is.length))
  | .endp,_ => skip
  | .tuple w p,xs =>
    skip <+> distribute s f p (xs.filter fun a => a.k == .arr && a.w == w)
  | .next i p ps,xs =>
    distribute s f p (project s xs i) <+> distribute s f ps xs

def copyRow (s : DB) (t : T) (j : Int) :=
  loop s fun r =>
    let out := t.up j
    let push := fun i => emit (duplicate r.z j) <+> emit (field out i (r.z.up j))
    if t.k = .lam then
      if r.rel = .res ∧ r.x.h = t.h ∧ capture t.site r.x.site ∈ s then push r.x.site else skip
    else if r.rel = .kid ∧ r.x = t then push r.index.natAbs else skip

def mergeRow (s : DB) (a b : T) :=
  loop s fun r =>
    if r.rel = .kid ∧ r.x = b then
      let p := field a r.index.natAbs
      emit (p r.z) <+> loop (readPort s p) fun x =>
        if x.k = K.obj ∧ r.z.k = K.obj then emit (collision x r.z) else skip
    else skip

def lookupRow (s : DB) (f a : T) :=
  loop s fun r =>
    if r.rel = .kid ∧ r.x = f then
      if r.index = 0 then invoke s r.z a (reply f a) else emit (reply f a r.z)
    else skip

def callbacks (s : DB) (m : Nat) (f a out : T) :=
  loop (readPort s (field f 0)) fun g =>
    loop (List.range (min a.w m)) fun i =>
      let cp := if 1 < a.w then emit (duplicate g (-(i:Int)-1)) else skip
      cp <+> loop (readPort s (field a i)) fun x => invoke s (a.cb g i) x (field out i)

def mapRow (s : DB) (m : Nat) (f a : T) :=
  emit (reply f a (f.array a.w)) <+> callbacks s m f a (f.array a.w)

def filterRow (s : DB) (m : Nat) (f a : T) :=
  let n := min a.w m
  let widths := loop (List.range (n+1)) fun w => emit (reply f a (f.array w))
  let moves := loop (List.range n) fun i =>
    loop (List.range (i+1)) fun j => loop (List.range (n-i)) fun r =>
      send s (field (a.up 0) i) (field (f.array (j+1+r)) j)
  widths <+> if 0 < a.w then
    emit (duplicate a 0) <+> callbacks s m f (a.up 0) (f.mask a.w) <+> moves
  else skip

def foldTurn (s : DB) (f a g t : T) (i : Nat) :=
  let p := t.args f i
  let step := send s (reply f a) (field p 0) <+> send s (field t i) (field p 1) <+>
    invoke s (t.cb g i) p (reply f a)
  if 1 < t.w then
    emit (duplicate f (-(i:Int)-1)) <+> emit (duplicate g (-(i:Int)-1)) <+> step
  else step

def foldRow (s : DB) (m : Nat) (f a : T) :=
  send s (field a 0) (reply f a) <+> loop (readPort s (field f 0)) fun g =>
    loop (readPort s (field a 1)) fun t =>
      if t.k = K.arr then loop (List.range (min t.w m)) (fun i => foldTurn s f a g t i) else skip

def applyRow (P : Program) (m : Nat) (s : DB) (f a : T) : Batch :=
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
      loop (readPort s (field a 0)) fun x => loop (readPort s (field a 1)) fun y =>
        if x.k = K.obj ∧ y.k = K.obj then emit (collision x y) <+> emit (p x) else skip
    else skip
  | .test => emit (p (sc f.h.length))
  | _ => skip

def fire (P : Program) (m : Nat) (s : DB) (r : Fact) :=
  match r.rel with
  | .copy => copyRow s r.x r.index
  | .merge => mergeRow s r.x r.y
  | .call => applyRow P m s r.x r.y
  | _ => skip

def rules (e : Source) (m : Nat) (s : DB) :=
  walk s [] e.expr (result 0 []) (sc 0) <+> loop s (fire e.program m s)
end Carry.Gen
