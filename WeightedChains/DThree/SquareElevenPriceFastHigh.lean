import WeightedChains.DThree.SquareElevenPriceFastReplay

/-! Kernel verification of the face prices for first counts 25 through 121. -/

namespace WeightedChains.DThree.SquareElevenPriceFastHigh

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

verifyElevenPrices checkedRange from 25 until 122

end WeightedChains.DThree.SquareElevenPriceFastHigh
