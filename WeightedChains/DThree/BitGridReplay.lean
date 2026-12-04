import WeightedChains.DThree.BitGridReplayCount
import WeightedChains.DThree.BitGridReplayRows
import WeightedChains.DThree.BitGridReplayTree
import Lean

/-! Kernel replay of the scaled box and central-edge prices on the 121-square. -/
namespace WeightedChains.DThree.BitGridReplay

open Lean Elab Command

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
set_option Elab.async false

/-- Split the calculation into independently checked row equalities. -/
elab "verifyBitGridRows" : command => do
  for h in [:122] do
    let name := mkIdent (.str .anonymous s!"bitGridRow{h}")
    let num := Syntax.mkNumLit (toString h)
    elabCommand (← `(@[simp] private theorem $name : rowChecked $num = true := by rfl))

verifyBitGridRows

private theorem all_rows (h : ℕ) (hh : h ≤ 121) : rowChecked h = true := by
  interval_cases h <;> simp

/-- Every grid cell has enough price. Only the two central residues are
priced exactly, and each of the central conflict edges has positive price. -/
theorem exists_certificate :
    ∃ box edge, (∀ a b, 110 < a ∨ 110 < b → box a b = 0) ∧
      (∀ d h u, 0 < edge d h u ↔ validEdge d h u) ∧ Scored box edge :=
  ⟨box, edge, box_support, edge_pos, scored_of_rows all_rows⟩

end WeightedChains.DThree.BitGridReplay
