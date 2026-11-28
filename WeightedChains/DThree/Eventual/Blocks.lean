import WeightedChains.DThree.Eventual.Tests

/-! Coordinate decompositions preserve rank, order, Hamming distance and tests. -/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset

/-- A partition of the coordinates into ordered blocks of sizes a and b. -/
structure Blocks (a b n : ℕ) where
  equiv : Word a × Word b ≃ Word n
  rank_eq : ∀ u v, rank (equiv (u,v)) = rank u + rank v
  le_iff : ∀ u v u' v', equiv (u,v) ≤ equiv (u',v') ↔ u ≤ u' ∧ v ≤ v'
  dist_eq : ∀ u v u' v', hammingDistance (equiv (u,v)) (equiv (u',v')) =
    hammingDistance u u' + hammingDistance v v'

private theorem dist_sum {n : ℕ} (x y : Word n) :
    hammingDistance x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  simp [hammingDistance, differingCoordinates, card_filter]

@[simp] theorem dist_self {n : ℕ} (x : Word n) : hammingDistance x x = 0 := by
  simp [dist_sum]

@[simp] theorem word_card (a : ℕ) : Fintype.card (Word a) = 4^a := by
  simp [Word, Cube, Fintype.card_pi]

def standard (a b : ℕ) : Blocks a b (a+b) where
  equiv := Fin.appendEquiv a b
  rank_eq u v := by
    change rank (Fin.append u v) = _
    unfold rank
    rw [Fin.sum_univ_add]
    simp
  le_iff u v u' v' := by
    change Fin.append u v ≤ Fin.append u' v' ↔ _
    constructor
    · intro h
      exact ⟨fun j ↦ by simpa using h (Fin.castAdd _ j),fun j ↦ by simpa using h (Fin.natAdd _ j)⟩
    · rintro ⟨h,g⟩ j
      exact Fin.addCases (motive := fun j ↦ Fin.append u v j ≤ Fin.append u' v' j)
        (fun j ↦ by simpa using h j) (fun j ↦ by simpa using g j) j
  dist_eq u v u' v' := by
    change hammingDistance (Fin.append u v) (Fin.append u' v') = _
    simp only [dist_sum]
    rw [Fin.sum_univ_add]
    simp

theorem rank_insert {m : ℕ} (i : Fin (m+1)) (d : Digit) (x : Word m) :
    rank (i.insertNth (α := fun _ ↦ Digit) d x) = d.val + rank x := by
  unfold rank
  rw [Fin.sum_univ_succAbove _ i]
  simp

private theorem dist_insert {m : ℕ} (i : Fin (m+1)) (d e : Digit) (x y : Word m) :
    hammingDistance (i.insertNth (α := fun _ ↦ Digit) d x) (i.insertNth (α := fun _ ↦ Digit) e y) =
      (if d ≠ e then 1 else 0) + hammingDistance x y := by
  simp only [dist_sum]
  rw [Fin.sum_univ_succAbove _ i]
  simp

private theorem le_insert {m : ℕ} (i : Fin (m+1)) (d e : Digit) (x y : Word m) :
    i.insertNth (α := fun _ ↦ Digit) d x ≤ i.insertNth (α := fun _ ↦ Digit) e y ↔ d ≤ e ∧ x ≤ y :=
  by
    change (∀ j, i.insertNth (α := fun _ ↦ Digit) d x j ≤ i.insertNth (α := fun _ ↦ Digit) e y j) ↔ _
    rw [Fin.forall_iff_succAbove i]
    simp [Pi.le_def]

private def rearrange (k m : ℕ) (i : Fin (m+1)) : Word (k+1) × Word m ≃ Word k × Word (m+1) :=
  let e := Fin.insertNthEquiv (fun _ : Fin (k+1) ↦ Digit) 0
  let f := Fin.insertNthEquiv (fun _ : Fin (m+1) ↦ Digit) i
  { toFun := fun (x,y) ↦ ((e.symm x).2, f ((e.symm x).1,y))
    invFun := fun (u,z) ↦ (e ((f.symm z).1,u), (f.symm z).2)
    left_inv := by rintro ⟨x,y⟩; simp
    right_inv := by rintro ⟨u,z⟩; simp }

/-- Adjoin the ith outside coordinate to the reserved block. -/
def special (k m : ℕ) (i : Fin (m+1)) : Blocks (k+1) m (k+(m+1)) where
  equiv := (rearrange k m i).trans (standard k (m+1)).equiv
  rank_eq x y := by
    obtain ⟨⟨t,u⟩,rfl⟩ := (Fin.insertNthEquiv (fun _ : Fin (k+1) ↦ Digit) 0).surjective x
    simp only [Equiv.trans_apply, rearrange, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    change rank ((standard k (m+1)).equiv (u,i.insertNth (α := fun _ ↦ Digit) t y)) =
      rank ((0 : Fin (k+1)).insertNth (α := fun _ ↦ Digit) t u) + rank y
    rw [Blocks.rank_eq, rank_insert, rank_insert]
    omega
  le_iff x y x' y' := by
    obtain ⟨⟨t,u⟩,rfl⟩ := (Fin.insertNthEquiv (fun _ : Fin (k+1) ↦ Digit) 0).surjective x
    obtain ⟨⟨t',u'⟩,rfl⟩ := (Fin.insertNthEquiv (fun _ : Fin (k+1) ↦ Digit) 0).surjective x'
    simp only [Equiv.trans_apply, rearrange, Equiv.coe_fn_mk,  Equiv.symm_apply_apply]
    change (standard k (m+1)).equiv (u,i.insertNth (α := fun _ ↦ Digit) t y) ≤
      (standard k (m+1)).equiv (u',i.insertNth (α := fun _ ↦ Digit) t' y') ↔
      (0 : Fin (k+1)).insertNth (α := fun _ ↦ Digit) t u ≤ (0 : Fin (k+1)).insertNth (α := fun _ ↦ Digit) t' u' ∧ y ≤ y'
    rw [Blocks.le_iff, le_insert, le_insert]
    tauto
  dist_eq x y x' y' := by
    obtain ⟨⟨t,u⟩,rfl⟩ := (Fin.insertNthEquiv (fun _ : Fin (k+1) ↦ Digit) 0).surjective x
    obtain ⟨⟨t',u'⟩,rfl⟩ := (Fin.insertNthEquiv (fun _ : Fin (k+1) ↦ Digit) 0).surjective x'
    simp only [Equiv.trans_apply, rearrange, Equiv.coe_fn_mk,  Equiv.symm_apply_apply]
    change hammingDistance ((standard k (m+1)).equiv (u,i.insertNth (α := fun _ ↦ Digit) t y))
      ((standard k (m+1)).equiv (u',i.insertNth (α := fun _ ↦ Digit) t' y')) =
      hammingDistance ((0 : Fin (k+1)).insertNth (α := fun _ ↦ Digit) t u) ((0 : Fin (k+1)).insertNth (α := fun _ ↦ Digit) t' u') + _
    rw [Blocks.dist_eq, dist_insert, dist_insert]
    omega

theorem special_insert {k m : ℕ} (i : Fin (m+1)) (t : Digit) (u : Word k) (y : Word m) :
    (special k m i).equiv ((0 : Fin (k+1)).insertNth (α := fun _ ↦ Digit) t u,y) =
      (standard k (m+1)).equiv (u,i.insertNth (α := fun _ ↦ Digit) t y) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (k+1) ↦ Digit) 0
  change (standard k (m+1)).equiv ((e.symm (e (t,u))).2,i.insertNth (α := fun _ ↦ Digit) (e.symm (e (t,u))).1 y) = _
  simp

variable {a b n k : ℕ} (F : Blocks a b n)

def Blocks.left (v : Word b) : Word a ↪ Word n where
  toFun u := F.equiv (u,v)
  inj' := fun _ _ h ↦ congrArg Prod.fst (F.equiv.injective h)

def Blocks.right (u : Word a) : Word b ↪ Word n where
  toFun v := F.equiv (u,v)
  inj' := fun _ _ h ↦ congrArg Prod.snd (F.equiv.injective h)

@[simp] theorem Blocks.left_apply (u : Word a) (v : Word b) : F.left v u = F.equiv (u,v) := rfl

@[simp] theorem Blocks.right_apply (u : Word a) (v : Word b) : F.right u v = F.equiv (u,v) := rfl

theorem Blocks.left_test (v : Word b) {T : Finset (Word a)} (h : Test k T) :
    Test k (T.map (F.left v)) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨u',hu',rfl⟩ := mem_map.mp hy
  obtain ⟨hc,hd⟩ := h.2 _ hu _ hu'
  change (F.equiv (u,v) ≤ F.equiv (u',v) ∨ F.equiv (u',v) ≤ F.equiv (u,v)) ∧ hammingDistance (F.equiv (u,v)) (F.equiv (u',v)) ≤ _
  simp only [F.le_iff, F.dist_eq, dist_self,
    and_true, le_refl, add_zero]
  exact ⟨hc,hd⟩

theorem Blocks.right_test (u : Word a) {T : Finset (Word b)} (h : Test k T) :
    Test k (T.map (F.right u)) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
  obtain ⟨v',hv',rfl⟩ := mem_map.mp hy
  obtain ⟨hc,hd⟩ := h.2 _ hv _ hv'
  change (F.equiv (u,v) ≤ F.equiv (u,v') ∨ F.equiv (u,v') ≤ F.equiv (u,v)) ∧ hammingDistance (F.equiv (u,v)) (F.equiv (u,v')) ≤ _
  simp only [F.le_iff, F.dist_eq, dist_self,
    le_refl, true_and, zero_add]
  exact ⟨hc,hd⟩

theorem Blocks.sum_eq {R : Type*} [AddCommMonoid R] (f : Word n → R) :
    ∑ x, f x = ∑ u, ∑ v, f (F.equiv (u,v)) := by
  rw [← F.equiv.sum_comp f, Fintype.sum_prod_type]

end WeightedChains.DThree.Eventual
