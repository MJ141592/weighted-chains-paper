import WeightedChains.DThree.SquareElevenSubtotals

/-! Exact cost of the complete certificate. -/

namespace WeightedChains.DThree.SquareElevenBudgetVerified
open SquareElevenTables SquareElevenChecks SquareElevenFace SquareElevenBudget SquareElevenSubtotals FibreTypes Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] witness profiles Eventual.family

theorem cost : common * (∑ t ∈ profiles 110, exterior witness.exterior.read t) +
    ∑ i : Index, rowWeight witness i = scale * (Eventual.family 121 11 11).card := by
  have faces : SquareTenRows.rowSum (faceSum witness.exterior.read) 111 =
      SquareTenRows.rowSum subtotalFace 111 := by
    rw [SquareTenRows.rowSum_eq, SquareTenRows.rowSum_eq]
    exact sum_congr rfl fun a ha ↦ faceChunks a (mem_range.mp ha)
  have prices : explicitCost witness = SquareTenRows.rowSum subtotalRows 256 := calc
    explicitCost witness = treeSum clipped (10+8) (0*2^10) := by
      delta explicitCost clipped
      simp only [show 10+8=18 from rfl, show 0*2^10=0 from rfl]
    _ = treeSum (fun j ↦ treeSum clipped 10 (j*2^10)) 8 0 := treeSum_group clipped 10 8 0
    _ = ∑ j ∈ range (2^8), treeSum clipped 10 ((0+j)*2^10) := treeSum_eq _ _ _
    _ = ∑ j ∈ range 256, subtotalRows j := by
      simp only [zero_add]
      exact sum_congr rfl fun i hi ↦ chunks i (mem_range.mp hi)
    _ = _ := (SquareTenRows.rowSum_eq _ _).symm
  have value : common * SquareTenRows.rowSum subtotalFace 111 +
      SquareTenRows.rowSum subtotalRows 256 =
      scale * 238767056665345394266504982179075668876840298130153790797380072906500855 := by rfl
  exact (congrArg₂ (fun x y : ℕ ↦ common*x+y)
    ((sum_exterior _).trans faces) ((explicitCost_eq _).symm.trans prices)).trans
    (value.trans (congrArg (scale*·) BitGridReplay.card_central.symm))

end WeightedChains.DThree.SquareElevenBudgetVerified
