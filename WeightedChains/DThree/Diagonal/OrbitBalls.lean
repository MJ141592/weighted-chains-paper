import WeightedChains.DThree.Diagonal.OrbitAverage

/-! A collective bound on the change in type multiplicity after correcting
several digits. The exponent depends on the number of corrected coordinates. -/

namespace WeightedChains.DThree.Diagonal

open WeightedChains.Cube Finset
noncomputable section

def ball {n : ℕ} (x : Word n) (r : ℕ) : Finset (Word n) :=
  univ.filter fun y ↦ hammingDistance x y ≤ r

def volume (n r : ℕ) := ∑ j ∈ range (r+1), n.choose j * 3^j

private def patch {n : ℕ} (x : Word n) (s : Finset (Fin n)) (digits : s → Fin 3) : Word n :=
  fun i ↦ if h : i ∈ s then (finSuccAboveEquiv (x i) (digits ⟨i,h⟩)).val else x i

private def patches {n : ℕ} (x : Word n) (s : Finset (Fin n)) :=
  univ.image (patch x s)

private theorem mem_patches {n : ℕ} (x y : Word n) :
    y ∈ patches x (differingCoordinates x y) := by
  let s := differingCoordinates x y
  have hdiff (i : s) : y i ≠ x i := (mem_filter.mp i.property).2.symm
  let digits (i : s) := (finSuccAboveEquiv (x i)).symm ⟨y i, hdiff i⟩
  apply mem_image.mpr
  refine ⟨digits,mem_univ _,?_⟩
  funext i
  by_cases h : i ∈ s
  · simp [patch,h,s,digits]
  · have he : x i = y i := by
      by_contra hn
      exact h (mem_filter.mpr ⟨mem_univ _,hn⟩)
    simpa [patch,h,s] using he

private theorem card_patches_le {n : ℕ} (x : Word n) (s : Finset (Fin n)) :
    (patches x s).card ≤ 3^s.card := by
  exact (card_image_le).trans_eq (by simp)

theorem card_ball_le {n : ℕ} (x : Word n) (r : ℕ) : (ball x r).card ≤ volume n r := by
  let sets (j : ℕ) := (univ : Finset (Fin n)).powersetCard j
  have cover : ball x r ⊆ (range (r+1)).biUnion (fun j ↦ (sets j).biUnion (patches x)) := by
    intro y hy
    let s := differingCoordinates x y
    have hs : s.card ≤ r := (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨s,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_patches x y⟩⟩
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  calc
    _ ≤ ∑ s ∈ sets j, (patches x s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ sets j, 3^j := sum_le_sum fun s hs ↦
      (card_patches_le x s).trans_eq (by rw [(mem_powersetCard.mp hs).2])
    _ = _ := by simp [sets,card_powersetCard]

def rotationOrbit {n : ℕ} (x : Word n) : Finset (Word n) :=
  univ.image fun p : Perm n ↦ rotate p x

/-- A Hamming correction of radius r costs at most one ball volume in orbit size. -/
theorem orbit_le_volume_mul {n r : ℕ} {y z : Word n} (h : hammingDistance z y ≤ r) :
    (rotationOrbit y).card ≤ (rotationOrbit z).card * volume n r := by
  have cover : rotationOrbit y ⊆ (rotationOrbit z).biUnion (fun x ↦ ball x r) := by
    intro u hu
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨rotate p z,mem_image.mpr ⟨p,mem_univ _,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,(rotate_distance p z y).le.trans h⟩⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ x ∈ rotationOrbit z, (ball x r).card := card_biUnion_le
    _ ≤ ∑ _x ∈ rotationOrbit z, volume n r := sum_le_sum fun x _ ↦ card_ball_le x r
    _ = _ := by simp

end
end WeightedChains.DThree.Diagonal
