import Payload
namespace Carry
open Bridge

def parsedSize : Bindings → E → Nat
  | [],x => bytes x
  | (z,y)::ds,x => 1+z.utf8ByteSize+bytes y+parsedSize ds x

theorem expandLimits {n m : Nat} (inc : n ≤ m) (d : Nat) :
    treeBound n d ≤ treeBound m d ∧ calls n d ≤ calls m d ∧ byteBound n d ≤ byteBound m d := by
  have a : volume n d ≤ volume m d := Depth.budget_mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul inc inc)) _) _
  have b : treeBound n d ≤ treeBound m d := Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ inc) _) (Nat.add_le_add_right a _)
  have c : ceiling (treeBound n d) ≤ ceiling (treeBound m d) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right b _)) _) (Nat.add_le_add_right b _))
      (Nat.add_le_add_right b _)
  exact ⟨b,Nat.add_le_add (Nat.mul_le_mul b a) (Nat.mul_le_mul_left 8 a),
    Nat.add_le_add b (Nat.mul_le_mul b (Nat.mul_le_mul_left 2 c))⟩

def Measured (r : Clock.Count E) (m d : Nat) : Prop :=
  visits r ≤ calls m d ∧
  (∀ u ∈ trace r ++ results r, bytes u ≤ byteBound m d) ∧
  ∀ k, bill (fun u => (m+bytes u+1)^k) r ≤ workBound m d k

theorem native_measured {ds x e d ev m} (same : Aligned ds x e)
    (ok : Depth.check e d ev = true) (inc : inputSize ds x e ≤ m) :
    Measured (Clock.run ds x) m d := by
  obtain ⟨sz,num⟩ := bound same ok
  obtain ⟨b,h,_⟩ := expandLimits inc d
  have c : ceiling (treeBound (inputSize ds x e) d) ≤ ceiling (treeBound m d) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right b _)) _) (Nat.add_le_add_right b _))
      (Nat.add_le_add_right b _)
  have cover : Sized (treeBound m d) (trace (Clock.run ds x) ++ results (Clock.run ds x)) :=
    fun u hu => ⟨Nat.le_trans (sz u hu).1 b, Nat.le_trans (sz u hu).2 c⟩
  refine ⟨Nat.le_trans num h,fun u hu => (cover u hu).bytes,fun k => ?_⟩
  apply Nat.le_trans (prefixBill (k:=k) cover (fun _ _ => Nat.le_refl _))
  apply Nat.mul_le_mul_right
  rw [List.length_append]
  exact Nat.add_le_add (Nat.le_trans num h) (by cases Clock.run ds x <;> simp [results])
end Carry
