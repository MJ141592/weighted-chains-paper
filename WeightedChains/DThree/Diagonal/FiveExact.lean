import WeightedChains.DThree.Diagonal.Five

/-! Numerical verification of the five-coordinate certificate by kernel reduction. -/

namespace WeightedChains.DThree.Diagonal.Five

open WeightedChains.Cube FiniteCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem verified_cost : cost typeRows = 491040*161 := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem verified_cliques : rows.all (fun r ↦ valid r.vertices) = true := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem verified_scores :
    (List.finRange 216).all (fun i ↦ Nat.ble (491040*population[i.val]) scores[i.val]) = true := by rfl

/-- In five dimensions the maximum is 161, attained only by the two central residues. -/
theorem five_cardinality_and_uniqueness (B : Finset (Word 5))
    (hB : KSeparated (B : Set (Word 5)) 2) :
    B.card ≤ 161 ∧ (B.card = 161 ↔ B = lowerResidueFinset 5 3 2 ∨ B = upperResidueFinset 5 3 2) := by
  apply cardinality_and_uniqueness_of_cover verified_cost _ (List.all_eq_true.mp verified_cliques) B hB
  intro i
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp verified_scores i (List.mem_finRange i))

end WeightedChains.DThree.Diagonal.Five
