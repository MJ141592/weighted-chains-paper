import WeightedChains.DThree.SquareTenData
import WeightedChains.DThree.SquareTenReplay

namespace WeightedChains.DThree.FibreConvolution

/-- A kernel-verified score certificate for every word type at (100,10). -/
theorem exists_scored : ∃ z, Scored z :=
  ⟨_,SquareTenReplay.scored_of_checked SquareTenData.all_checked⟩

end WeightedChains.DThree.FibreConvolution
