import BindWork
namespace Carry.Work
open Bridge Native

def defs : Bindings → Defs
  | [] => emptyDefs
  | (k,v)::xs => save (defs xs) k v

def cached (k : String) : Bindings → E × Nat
  | [] => (emptyDefs k,1)
  | (x,v)::xs =>
    if x = k then (v,2+len k+len x)
    else let r := cached k xs; (r.1,2+len k+len x+r.2)

theorem cache_exact (bs k) :
    cached k bs = (defs bs k,seek k (keyList bs)) := by
  induction bs with
  | nil => rfl
  | cons z bs ih =>
    cases z
    simp only [defs,save,cached,ih,keyList,List.map_cons,seek]
    split <;> rename_i h
    · subst_vars;simp [Nat.add_comm]
    · simp [Ne.symm h,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

/-- Every delayed cell pays once for pushing and once for rebuilding.
    Values returned from save are references. No traversal of those values
    is needed for linking. -/
def linkTime (xs : List String) : E → Nat
  | .g k => 1+seek k xs
  | .ref _ t | .obj t | .lam _ t => 2+linkTime xs t
  | .ap x y | .cell _ x y => 3+linkTime xs x+linkTime xs y
  | _ => 1

def linkMeter (bs : Bindings) (e : E) (ps : Prefix) : E × Nat :=
  match e with
  | .g k =>
    let r := cached k bs
    (rebuild ps (.ref k r.1),1+r.2+ps.length)
  | .ref k x =>
    let a := linkMeter bs x []
    (rebuild ps (.ref k a.1),2+a.2+ps.length)
  | .obj x =>
    let a := linkMeter bs x []
    (rebuild ps (.obj a.1),2+a.2+ps.length)
  | .lam p x =>
    let a := linkMeter bs x []
    (rebuild ps (.lam p a.1),2+a.2+ps.length)
  | .ap f x =>
    let a := linkMeter bs f []
    let b := linkMeter bs x []
    (rebuild ps (.ap a.1 b.1),3+a.2+b.2+ps.length)
  | .cell k x y =>
    let a := linkMeter bs x []
    let b := linkMeter bs y ((k,a.1)::ps)
    (b.1,2+a.2+b.2)
  | t => (rebuild ps t,1+ps.length)

theorem link_correct (bs e ps) :
    linkMeter bs e ps = (linkLoop (defs bs) e ps,linkTime (keyList bs) e+ps.length) := by
  induction e generalizing ps <;> simp [linkMeter,linkLoop,linkTime,cache_exact, *] <;> omega

def linkPrice (M : Nat) := 4+(2+M)*M
theorem link_time {M xs t} (h : volumeNames xs+bytes t ≤ M) :
    linkTime xs t ≤ linkPrice M*nodes t := by
  have p : 4 ≤ linkPrice M := by unfold linkPrice;omega
  induction t with
  | g k =>
    simp only [bytes,content] at h
    have := Nat.le_trans (seek_time k xs)
      (Nat.add_le_add_right (Nat.mul_le_mul (by unfold len;omega : 2+len k ≤ 2+M)
        (by omega : volumeNames xs ≤ M)) 1)
    simp only [linkTime,nodes,Nat.mul_one,linkPrice];omega
  | lam _ t ih | ref _ t ih | obj t ih =>
    simp only [bytes,nodes,content] at h
    have := ih (by rw [bytes];omega)
    simp only [linkTime,nodes,Nat.mul_add,Nat.mul_one];omega
  | ap a b i j | cell _ a b i j =>
    simp only [bytes,nodes,content] at h
    have := i (by rw [bytes];omega);have := j (by rw [bytes];omega)
    simp only [linkTime,nodes,Nat.mul_add,Nat.mul_one];omega
  | _ => simp only [linkTime,nodes,Nat.mul_one];omega

def driver (xs : List String) : Bindings → E → Nat
  | [],x => 1+linkTime xs x
  | (k,v)::ds,x => 2+linkTime xs v+driver (k::xs) ds x

theorem driver_time {M xs ds x} (h : volumeNames xs+parsedSize ds x ≤ M) :
    driver xs ds x ≤ (linkPrice M+2)*parsedSize ds x+1 := by
  induction ds generalizing xs with
  | nil =>
    rw [parsedSize] at h
    have t := link_time h
    have := Nat.mul_le_mul_left (linkPrice M) (show nodes x ≤ bytes x from Nat.le_add_right _ _)
    rw [driver,parsedSize,Nat.add_mul];omega
  | cons z ds ih =>
    obtain ⟨k,v⟩ := z
    rw [parsedSize] at h
    have t := link_time (by omega : volumeNames xs+bytes v ≤ M)
    have b := ih (xs:=k::xs) (by rw [volumeNames];unfold len;omega)
    have := Nat.mul_le_mul_left (linkPrice M) (show nodes v ≤ bytes v from Nat.le_add_right _ _)
    rw [driver,parsedSize,Nat.mul_add (linkPrice M+2),Nat.mul_add (linkPrice M+2),
      Nat.mul_add (linkPrice M+2),Nat.mul_one,Nat.add_mul _ _ (bytes v)]
    omega
#print axioms link_correct
end Carry.Work
