import WeightedChains.DThree.SquareElevenPriceFastReplay

/-! Kernel verification of the face prices for first counts 0 through 24. -/

namespace WeightedChains.DThree.SquareElevenPriceFastLow

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

verifyElevenPrices checkedRange from 0 until 25

end WeightedChains.DThree.SquareElevenPriceFastLow
