import NativeBound
namespace Carry
open Bridge
theorem patternBytes {p : P} {w : Nat} (h : patternWidth p ≤ w) : pBytes p ≤ pins p*w := by
  induction p with
  | lo | hi => simpa [pins,pBytes] using h
  | nil => exact Nat.zero_le _
  | cons a b ih ik =>
    rw [patternWidth,Nat.max_le] at h
    have := ih h.1;have := ik h.2
    rw [pBytes,pins,Nat.add_mul,Nat.add_mul];omega

theorem contentBound {x w} (h : width x ≤ w) : content x ≤ nodes x*(2*w) := by
  induction x <;> simp only [width,Nat.max_le,content,nodes,Nat.add_mul,Nat.one_mul] at *
  case lam p b ih =>
    have := ih h.2
    have r := Nat.le_trans (patternBytes h.1) (Nat.mul_le_mul_left _ (by omega : w ≤ 2*w))
    omega
  all_goals first | omega | (rename_i ih;have := ih (by omega);omega) | (rename_i ih ik;have := ih (by omega);have := ik (by omega);omega)

def bytes (x : E) := nodes x + content x
noncomputable def byteBound (n d : Nat) :=
  treeBound n d + treeBound n d * (2 * ceiling (treeBound n d))
noncomputable def workBound (n d k : Nat) :=
  (calls n d+1)*(n+byteBound n d+1)^k

theorem Fits.bytes {n d x} (h : Fits (treeBound n d) x) :
    Carry.bytes x ≤ byteBound n d :=
  Nat.add_le_add h.1 (Nat.le_trans (contentBound h.2) (Nat.mul_le_mul_right _ h.1))

theorem prefixBill {xs : List E} {n d k} {cost : E → Nat}
    (size : Sized (treeBound n d) xs)
    (charge : ∀ x ∈ xs, cost x ≤ (n+bytes x+1)^k) :
    (xs.map cost).sum ≤ xs.length*(n+byteBound n d+1)^k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (cost x)]
    exact Nat.add_le_add (ih (fun y h => size _ (.tail _ h)) (fun y h => charge _ (.tail _ h)))
      (Nat.le_trans (charge _ (.head _)) (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.add_le_add_left (size _ (.head _)).bytes _) _) _))

theorem native_bytes {ds x e d ev} (same : Aligned ds x e)
    (ok : Depth.check e d ev = true) (k : Nat) :
    let n := inputSize ds x e
    let r := Clock.run ds x
    r.erase = Native.run ds x ∧
    (∀ u ∈ trace r ++ results r, bytes u ≤ byteBound n d) ∧
    bill (fun u => (n+bytes u+1)^k) r ≤ workBound n d k := by
  obtain ⟨size,num⟩ := bound same ok
  refine ⟨Clock.eraseRun _ _,fun u h => (size u h).bytes,?_⟩
  apply Nat.le_trans (prefixBill (k:=k) size (fun _ _ => Nat.le_refl _))
  apply Nat.mul_le_mul_right
  rw [List.length_append]
  exact Nat.add_le_add num (by cases Clock.run ds x <;> simp [results])

theorem native_bytes_out {ds x e d ev v} (same : Aligned ds x e)
    (ok : Depth.check e d ev = true) (completed : Native.run ds x = .ok v) :
    bytes v ≤ byteBound (inputSize ds x e) d := by
  obtain ⟨er,h,_⟩ := native_bytes same ok 0
  rw [completed] at er
  cases he : Clock.run ds x <;> rw [he] at h er
  · cases er;exact h _ (List.mem_append_right _ (.head _))
  · contradiction
#print axioms native_bytes
end Carry
