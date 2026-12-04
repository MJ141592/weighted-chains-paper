import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

/-!
# Coordinate partitions with bounded window sizes

Remove blocks of size `b` until the remaining coordinates fit in a final
block of size between `b` and `2 * b`.
-/

namespace WeightedChains.DThree.WindowPartition

open Finset

private theorem partition_finset {α : Type*} [DecidableEq α] {b : ℕ} (hb : 0 < b)
    (S : Finset α) (fit : b ≤ S.card) :
    ∃ P : Finset (Finset α), (P : Set (Finset α)).PairwiseDisjoint id ∧
      P.biUnion id = S ∧ ∀ T ∈ P, b ≤ T.card ∧ T.card ≤ 2 * b := by
  by_cases small : S.card ≤ 2 * b
  · exact ⟨{S}, by simp, by simp, by simpa using And.intro fit small⟩
  · obtain ⟨T, sub, size⟩ := exists_subset_card_eq fit
    have rem : (S \ T).card = S.card - b := by rw [card_sdiff_of_subset sub, size]
    obtain ⟨P, pair, cover, bounds⟩ := partition_finset hb (S \ T) (by omega)
    refine ⟨insert T P, ?_, ?_, ?_⟩
    · rw [coe_insert]
      apply pair.insert
      intro U hU _
      have inRem : U ⊆ S \ T := cover ▸ subset_biUnion_of_mem id hU
      exact disjoint_sdiff.mono_right inRem
    · rw [biUnion_insert, cover, id_eq, union_sdiff_of_subset sub]
    · intro U hU
      rcases mem_insert.mp hU with rfl | hin
      · omega
      · exact bounds U hin
termination_by S.card
decreasing_by omega

/-- Partition the coordinates into windows of size between `b` and `2 * b`. -/
theorem partition_exists {n b : ℕ} (hb : 0 < b) (fit : b ≤ n) :
    ∃ P : Finset (Finset (Fin n)), (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      P.biUnion id = Finset.univ ∧ ∀ T ∈ P, b ≤ T.card ∧ T.card ≤ 2 * b :=
  partition_finset hb univ (by simpa using fit)

end WeightedChains.DThree.WindowPartition
