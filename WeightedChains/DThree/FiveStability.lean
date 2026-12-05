import WeightedChains.DThree.FiveStabilityLocal
import WeightedChains.DThree.FiveStabilityNormalized

/-! The separation-five stability tail from the finite normalized path and
Lubell gap hypotheses. -/

namespace WeightedChains.DThree.FiveStability

open WeightedChains.Cube WeightedChains.DThree.Eventual

/-- For every dimension at least 204, normalized path distributions in
dimensions 30 and 99 and the five-cube Lubell gap imply the central residue
bound and its complete equality classification. -/
theorem five_tail (paths30 : NormalizedPaths 5 30) (paths99 : NormalizedPaths 5 99)
    (gap : FiveLymGap) {n : ℕ} (hn : 204 ≤ n) (B : Finset (Word n))
    (hB : KSeparated (B : Set (Word n)) 5) :
    B.card ≤ (lowerResidueFinset n 3 5).card ∧
      (B.card = (lowerResidueFinset n 3 5).card ↔
        B = lowerResidueFinset n 3 5 ∨ B = upperResidueFinset n 3 5) :=
  five_tail_of_normalized paths99 paths30 (sixBoxRecognition gap) hn B hB

end WeightedChains.DThree.FiveStability
