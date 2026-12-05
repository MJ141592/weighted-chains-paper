import WeightedChains.DThree.SquareElevenPriceFastLow
import WeightedChains.DThree.SquareElevenPriceFastHigh

/-! Kernel verification of the 122 face convolution slices. -/

namespace WeightedChains.DThree.SquareElevenPricesVerified
open SquareElevenTables SquareElevenFace

theorem checked_all (a : ℕ) (ha : a ≤ 121) :
    checked witness.exterior.read witness.extra.read a = true := by
  by_cases h : a < 25
  · exact SquareElevenPriceFastLow.checkedRange a (Nat.zero_le _) h
  · exact SquareElevenPriceFastHigh.checkedRange a (show 25 ≤ a from Nat.le_of_not_gt h)
      (show a < 122 from Nat.lt_succ_of_le ha)

end WeightedChains.DThree.SquareElevenPricesVerified
