import Mathlib

/-! A sorted list of incident clique indices gives a certified lower
bound on total incidence. Inputs are packed in 18-bit nonzero digits. -/

namespace WeightedChains.DThree.SquareElevenLinks
open Finset

/-- A terminating fold with an explicit fuel. Insufficient fuel or an
incorrect identifier can only decrease the returned lower bound. -/
def score (record : ℕ → ℕ) (weight : ℕ → ℕ) (hit : ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, cap, packed =>
    let digit := packed % 262144
    let i := digit-1
    if 0 < digit ∧ i < cap then
      let v := record i
      if hit v then
        weight v + score record weight hit fuel i (packed >>> 18)
      else 0
    else 0

theorem score_le (rec wt : ℕ → ℕ) (hit : ℕ → Bool) (fuel cap packed : ℕ) :
    score rec wt hit fuel cap packed ≤
      ∑ i ∈ range cap, if hit (rec i) then wt (rec i) else 0 := by
  induction fuel generalizing cap packed with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    let i := packed % 262144 - 1
    rw [score]
    change (if 0 < packed % 262144 ∧ i < cap then _ else 0) ≤ _
    split_ifs with ok
    · change (if hit (rec i) then wt (rec i) + score rec wt hit fuel i (packed >>> 18) else 0) ≤ _
      split_ifs with good
      · have earlier := ih i (packed >>> 18)
        have subset : range (i+1) ⊆ range cap := range_mono ok.2
        have bound := sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ ↦ Nat.zero_le _)
          (f := fun j ↦ if hit (rec j) then wt (rec j) else 0)
        rw [sum_range_succ] at bound
        simp only [good, if_true] at bound
        exact le_trans (Nat.add_le_add_left earlier _) (by simpa [Nat.add_comm] using bound)
      · exact Nat.zero_le _
    · exact Nat.zero_le _

end WeightedChains.DThree.SquareElevenLinks
