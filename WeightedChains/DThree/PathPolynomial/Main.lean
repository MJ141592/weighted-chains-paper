import WeightedChains.DThree.PathPolynomial.Bound
import WeightedChains.DThree.PathPolynomial.Verified

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube

/-- All n ≥ 2, with equality precisely at the lower and upper central residues. -/
theorem two_cardinality_and_uniqueness {n : ℕ} (hn : 2 ≤ n)
    (B : Finset (Cube n 3)) (hB : KSeparated (B : Set (Cube n 3)) 2) :
    B.card ≤ (lowerResidueFinset n 3 2).card ∧
      (B.card = (lowerResidueFinset n 3 2).card ↔
        B = lowerResidueFinset n 3 2 ∨ B = upperResidueFinset n 3 2) := by
  by_cases h : n ≤ 26
  · exact finite_case hn (verified n hn h) B hB
  · exact large_case (verified 12 (by omega) (by omega)) (by omega) B hB

end WeightedChains.DThree.PathPolynomial
