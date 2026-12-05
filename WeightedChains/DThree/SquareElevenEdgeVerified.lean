import WeightedChains.DThree.SquareElevenEdgeReplay

/-! Every central type move has a registered positive two-word witness. -/

namespace WeightedChains.DThree.SquareElevenEdgeVerified

open Lean Elab Command SquareElevenTables SquareElevenEdgeReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
set_option Elab.async false

elab "checkElevenEdgeSlices" : command => do
  for a in [:122] do
    let name := mkIdent (.str .anonymous s!"edgeSlice{a}")
    let n := Syntax.mkNumLit (toString a)
    elabCommand (← `(@[simp] private theorem $name :
      checked (record witness) (edgeEntry witness) $n = true := by rfl))

checkElevenEdgeSlices

theorem checked_all (a : ℕ) (ha : a < 122) :
    checked (record witness) (edgeEntry witness) a = true := by
  interval_cases a <;> simp

end WeightedChains.DThree.SquareElevenEdgeVerified
