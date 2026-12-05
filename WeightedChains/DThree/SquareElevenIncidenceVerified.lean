import WeightedChains.DThree.SquareElevenIncidence0
import WeightedChains.DThree.SquareElevenIncidence1
import WeightedChains.DThree.SquareElevenIncidence2
import WeightedChains.DThree.SquareElevenIncidence3
import WeightedChains.DThree.SquareElevenIncidence4
import WeightedChains.DThree.SquareElevenIncidence5
import WeightedChains.DThree.SquareElevenValidVerified

/-! Every registered row and its contribution at each type are checked on
the packed certificate. -/
namespace WeightedChains.DThree.SquareElevenIncidenceVerified

open SquareElevenTables SquareElevenChecks

theorem valid_all (i : ℕ) (hi : i < 200035) : validAt witness i = true :=
  SquareElevenValidVerified.valid_all i hi

set_option maxHeartbeats 0 in
theorem check_links_all (a : ℕ) (ha : a ≤ 121) : checkLinks witness a = true := by
  interval_cases a <;> simp

end WeightedChains.DThree.SquareElevenIncidenceVerified
