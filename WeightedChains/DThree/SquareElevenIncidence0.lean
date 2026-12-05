import WeightedChains.DThree.SquareElevenLinkSlices

/-! Incidence checks for first digit counts 0 through 11. -/
namespace WeightedChains.DThree.SquareElevenLinkSlices

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false

verifyElevenLinksAt 0
verifyElevenLinksAt 1
verifyElevenLinksAt 2
verifyElevenLinksAt 3
verifyElevenLinksAt 4
verifyElevenLinksAt 5
verifyElevenLinksAt 6
verifyElevenLinksAt 7
verifyElevenLinksAt 8
verifyElevenLinksAt 9
verifyElevenLinksAt 10
verifyElevenLinksAt 11

end WeightedChains.DThree.SquareElevenLinkSlices
