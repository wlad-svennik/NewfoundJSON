import CallBudget
namespace Wire.Cost
open Bridge Native

theorem tree_data {go e} (p : pureJSON e = true) :
    tree go e = pay (nodes e) (give e) := by
  induction e <;> try cases p
  case obj i => simp only [tree,nodes,i p]; rfl
  case cell i j =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp p
    simp only [tree,nodes,i a,j b,pay,give,next,Nat.add_zero,Nat.add_assoc]
  all_goals rfl

theorem eager_cost {model go f a z g r n arg} (pred : Predict model go) (runs : Runs go)
    (hf : Rep f g) (ha : Within (Rep a) n (arg ()))
    (ok : price model f a = some z) :
    Within (Rep z.1) (1+(n+z.2.val)) (invoke go g r arg) := by
  unfold invoke
  refine charge (Nat.le_refl 1) ?_
  split
  · exact (eager ok hf (by simp) rfl).elim
  · exact (eager ok hf (by simp) rfl).elim
  · exact (eager ok hf (by simp) rfl).elim
  · exact bind_ok ha fun _ h => price_ok pred runs hf h ok

theorem branch_cost {go c x y a b u i j k}
    (hc : Within (Rep u) i (go c))
    (hx : Within (Rep (.data a)) j (go x))
    (hy : Within (Rep (.data b)) k (go y)) :
    Within (Rep (.data (Fold.joinState a b))) (3 + (i + max j k))
      (tree go (.ap (.fn "If") (arr [c,x,y]))) := by
  rw [show 3+(i + max j k) = 1 + (1 + (1 + (i + max j k))) by omega]
  simp only [tree]
  refine charge (Nat.le_refl 1) (bind_ok (P:=fun f => f = .fn "If") (n:=1)
    ⟨Nat.le_refl _,rfl⟩ ?_)
  rintro _ rfl
  change Within _ _ (pay 1 (next (go c) _))
  refine charge (Nat.le_refl 1) (bind_ok hc ?_)
  intro v _
  split
  · exact hx.mono (Nat.le_max_left ..) (fun _ h => .data (Fold.join_ok (.inl h.info)))
  · exact hy.mono (Nat.le_max_right ..) (fun _ h => .data (Fold.join_ok (.inr h.info)))
  · exact err

theorem logic_cost {go isOr x y u w i j}
    (hx : Within (Rep u) i (go x))
    (hy : Within (Rep w) j (go y)) :
    Within (Rep (.data (.atom false (.num 5)))) (3 + (i + j))
      (tree go (.ap (.fn (logicName isOr)) (arr [x,y]))) := by
  have tail : Within (Rep (.data (.atom false (.num 5)))) j
      (next (go y) fun v =>
        match v with
        | .lit "bool" "true" => give (boolLit true)
        | .lit "bool" "false" => give (boolLit false)
        | _ => fail "expected a boolean") := by
    rw [show j = j + 0 by omega]
    refine bind_ok hy fun v _ => ?_
    split
    · exact ret (.data (truth_ok true))
    · exact ret (.data (truth_ok false))
    · exact err
  rw [show 3 + (i + j) = 1 + (1 + (1 + (i + j))) by omega]
  cases isOr <;> simp only [logicName,tree] <;>
    refine charge (Nat.le_refl 1) (bind_ok (P:=fun f => f = _) (n:=1) ⟨Nat.le_refl _,rfl⟩ ?_) <;>
    (rintro _ rfl; change Within _ _ (pay 1 (next (go x) _));
     refine charge (Nat.le_refl 1) (bind_ok hx ?_); intro v _;
     split;
     · first | exact tail | exact ret (.data (truth_ok true))
     · first | exact ret (.data (truth_ok false)) | exact tail
     · exact err)

theorem items_cost {go f xs s t k} (els : ∀ x ∈ xs, Fits s x)
    (each : ∀ x, Fits s x → Within (Rep (.data t)) k (go (.ap f x))) :
    Within (fun v => ∃ ys, v = arr ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, Fits t y)
      (1 + xs.length * (1+k)) (loop go f xs) := by
  induction xs with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,loop]
    exact charge (Nat.le_refl 1) (ret ⟨[],rfl,rfl,by simp⟩)
  | cons x xs ih =>
    rw [loop,List.length_cons,Nat.succ_mul]
    have tail := ih (fun _ m => els _ (.tail _ m))
    rw [show 1 + (xs.length * (1+k) + (1+k)) =
      1 + (k + (1 + xs.length * (1+k) + 0)) by omega]
    refine charge (Nat.le_refl 1) (bind_ok (each x (els _ (.head _))) ?_)
    intro y hy
    refine bind_ok tail ?_
    rintro _ ⟨ys,rfl,len,all⟩
    exact ret ⟨y::ys,rfl,by simp [len],List.forall_mem_cons.mpr ⟨hy.info,all⟩⟩

theorem mapped_cost {go f x n s t k} (h : Fits (.many n s) x)
    (each : ∀ x, Fits s x → Within (Rep (.data t)) k (go (.ap f x))) :
    Within (Rep (.data (.many n t))) (1 + n.val * (1+k)) (mapped go f x) := by
  rw [Fits] at h
  obtain ⟨xs,rfl,cap,els⟩ := h
  unfold mapped; split
  · exact err
  rename_i u _
  have e := arr_inj u.property
  rw [← e]
  apply (items_cost els each).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) 1)
  rintro _ ⟨ys,rfl,len,all⟩
  exact .data (by rw [Fits]; exact ⟨ys,rfl,len ▸ cap,all⟩)

theorem partial_cost {go f g i} (h : Within (Rep f) i (tree go g)) :
    Within (fun v => ∃ u, v = .ap (.fn "Map") u ∧ Rep f u) (3 + i)
      (tree go (.ap (.fn "Map") g)) := by
  rw [show 3+i = 1 + (1 + (1 + (i + 0))) by omega]; simp only [tree]
  refine charge (Nat.le_refl 1) (bind_ok (P:=fun x => x = .fn "Map") (n:=1)
    ⟨Nat.le_refl _,rfl⟩ ?_)
  rintro _ rfl
  refine charge (Nat.le_refl 1) (bind_ok h ?_)
  intro x p
  rw [dispatch]; split
  · exact ret ⟨_,rfl,p⟩
  · exact err

def mapBill (i j n k : B) : B :=
  .plus (.num 1) (.plus (.plus (.num 3) i)
    (.plus (.num 1) (.plus j (.plus (.num 1) (.times n (.plus (.num 1) k))))))

theorem map_cost {go f a g n s t} {i j k : B}
    (hf : Within (Rep f) i.val (tree go g))
    (ha : Within (Rep (.data (.many n s))) j.val (tree go a))
    (each : ∀ v y, Rep f v → Fits s y → Within (Rep (.data t)) k.val (go (.ap v y))) :
    Within (Rep (.data (.many n t))) (mapBill i j n k).val
      (tree go (.ap (.ap (.fn "Map") g) a)) := by
  rw [tree]
  refine charge (Nat.le_refl 1) (bind_ok (partial_cost hf) ?_)
  rintro _ ⟨u,rfl,p⟩
  refine charge (Nat.le_refl 1) (bind_ok ha ?_)
  intro arg q
  exact mapped_cost q.info (fun y h => each _ y p h)
theorem filtered_cost {go f x n s t k} (h : Fits (.many n s) x)
    (each : ∀ x, Fits s x → Within (Rep (.data t)) k (go (.ap f x))) :
    Within (Rep (.data (.many n s))) (1 + n.val * (1 + (1+k))) (filtered go f x) := by
  have data := h
  rw [Fits] at h
  obtain ⟨xs,rfl,cap,els⟩ := h
  rw [filtered,read_array]
  rw [Nat.mul_add n.val 1,Nat.mul_one,show 1 + (n.val + n.val * (1+k)) =
      (1 + n.val * (1+k)) + (n.val + 0) by omega]
  refine bind_ok ((items_cost els each).weaken (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ cap) 1)) ?_
  rintro _ ⟨bs,rfl,_,_⟩
  simp only [applyMask,read_array]
  refine charge cap ?_
  split
  · exact err
  · rename_i ys _
    exact ret (Rep.data (fits_sublist data ys.property.sublist))

theorem partial_filter_cost {go f g i} (h : Within (Rep f) i (tree go g)) :
    Within (fun v => ∃ u, v = .ap (.fn "Filter") u ∧ Rep f u) (3 + i)
      (tree go (.ap (.fn "Filter") g)) := by
  rw [show 3+i = 1 + (1 + (1 + (i + 0))) by omega]; simp only [tree]
  refine charge (Nat.le_refl 1) (bind_ok (P:=fun x => x = .fn "Filter") (n:=1)
    ⟨Nat.le_refl _,rfl⟩ ?_)
  rintro _ rfl
  refine charge (Nat.le_refl 1) (bind_ok h ?_)
  intro x p
  rw [dispatch]; split
  · exact ret ⟨_,rfl,p⟩
  · exact err

theorem filter_cost {go f a g n s t} {i j k : B}
    (hf : Within (Rep f) i.val (tree go g))
    (ha : Within (Rep (.data (.many n s))) j.val (tree go a))
    (each : ∀ v y, Rep f v → Fits s y → Within (Rep (.data t)) k.val (go (.ap v y))) :
    Within (Rep (.data (.many n s))) (mapBill i j n (.plus (.num 1) k)).val
      (tree go (.ap (.ap (.fn "Filter") g) a)) := by
  rw [tree]
  refine charge (Nat.le_refl 1) (bind_ok (partial_filter_cost hf) ?_)
  rintro _ ⟨u,rfl,p⟩
  refine charge (Nat.le_refl 1) (bind_ok ha ?_)
  intro arg q
  exact filtered_cost q.info (fun y h => each _ y p h)
end Wire.Cost
