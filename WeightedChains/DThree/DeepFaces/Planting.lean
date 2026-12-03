import WeightedChains.DThree.DeepFaces.Witnesses
import WeightedChains.DThree.TwoDiagonals.Slices

/-! Excluding a marked word forces a large deficit on every suitably planted face. -/

namespace WeightedChains.DThree.DeepFaces
open WeightedChains.DThree.Diagonal (antichain)
open WeightedChains.Cube WeightedChains.DThree.Eventual
open WeightedChains.DThree.Truncated WeightedChains.DThree.TwoDiagonals Finset
noncomputable section

/-- Freeze a block of ones and a disjoint block of twos. -/
def planted {m t : ℕ} (F : Finset (Word (m+(t+t)))) : Finset (Word m) :=
  univ.filter (fun y ↦ Fin.append y (middlePair t) ∈ F)

private theorem short_distance {m : ℕ} (x y : Word m) : hammingDistance x y ≤ m := by
  simpa only [hammingDistance,differingCoordinates,card_univ,Fintype.card_fin] using
    (card_le_card (filter_subset (fun j ↦ x j ≠ y j) (univ : Finset (Fin m))))

theorem planted_antichain {m t k : ℕ} (F : Finset (Word (m+(t+t))))
    (sep : KSeparated (F : Set (Word (m+(t+t)))) k) (small : m ≤ k) :
    antichain (planted F) := by
  intro x hx y hy le
  by_contra ne
  have diff : Fin.append x (middlePair t) ≠ Fin.append y (middlePair t) := by
    intro h
    apply ne
    funext i
    simpa using congrFun h (Fin.castAdd _ i)
  have far := sep (mem_filter.mp hx).2 (mem_filter.mp hy).2 (join_le le le_rfl) diff
  rw [dist_join,dist_self,add_zero] at far
  exact (short_distance x y).not_gt (by omega)

/-- A selected word which is two everywhere except in the first frozen
block excludes a downward ball on the free coordinates. The first frozen
block may contain any digits at least one. -/
theorem planted_excludes {m t k : ℕ} (F : Finset (Word (m+(t+t))))
    (sep : KSeparated (F : Set (Word (m+(t+t)))) k)
    (z : Word t) (above : (fun _ ↦ 1) ≤ z)
    (point : Fin.append (fun _ : Fin m ↦ (2 : Digit)) (Fin.append z (fun _ : Fin t ↦ 2)) ∈ F)
    {y : Word m} (low : y ≤ (fun _ ↦ 2)) (ne : y ≠ (fun _ ↦ 2))
    (close : hammingDistance y (fun _ ↦ 2) + t ≤ k) : y ∉ planted F := by
  intro hy
  have d : Fin.append y (middlePair t) ≠
      Fin.append (fun _ : Fin m ↦ (2 : Digit)) (Fin.append z (fun _ : Fin t ↦ 2)) := by
    intro e
    apply ne
    funext i
    simpa using congrFun e (Fin.castAdd _ i)
  have far := sep (mem_filter.mp hy).2 point (join_le low (join_le above le_rfl)) d
  rw [middlePair,dist_join,dist_join,dist_self,add_zero] at far
  have bound := short_distance (fun _ : Fin t ↦ (1 : Digit)) z
  omega

/-- Every compatible ten-dimensional planted face has deficit at least fourteen. -/
theorem planted_even {t k : ℕ} (F : Finset (Word (10+(t+t))))
    (sep : KSeparated (F : Set (Word (10+(t+t)))) k) (large : 10 ≤ k) (budget : 3+t ≤ k)
    (z : Word t) (above : (fun _ ↦ 1) ≤ z)
    (point : Fin.append (fun _ : Fin 10 ↦ (2 : Digit)) (Fin.append z (fun _ : Fin t ↦ 2)) ∈ F) :
    (planted F).card+14 ≤ 116304 := by
  apply even_ball (planted_antichain F sep large)
  intro y rank_y le dist
  apply planted_excludes F sep z above point le _ (by omega)
  intro eq
  simp [eq,rank] at rank_y

/-- Every compatible eleven-dimensional planted face has deficit at least four. -/
theorem planted_odd {t k : ℕ} (F : Finset (Word (11+(t+t))))
    (sep : KSeparated (F : Set (Word (11+(t+t)))) k) (large : 11 ≤ k) (budget : 4+t ≤ k)
    (z : Word t) (above : (fun _ ↦ 1) ≤ z)
    (point : Fin.append (fun _ : Fin 11 ↦ (2 : Digit)) (Fin.append z (fun _ : Fin t ↦ 2)) ∈ F) :
    (planted F).card+4 ≤ 440484 := by
  apply odd_ball (planted_antichain F sep large)
  intro y rank_y le dist
  apply planted_excludes F sep z above point le _ (by omega)
  intro eq
  simp [eq,rank] at rank_y

end
end WeightedChains.DThree.DeepFaces
