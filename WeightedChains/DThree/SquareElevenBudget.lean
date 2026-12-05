import WeightedChains.DThree.SquareElevenChecks
import WeightedChains.DThree.BitGridReplayCount

/-! Summing the explicit prices in a binary tree bounds evaluation depth. -/

namespace WeightedChains.DThree.SquareElevenBudget
open SquareElevenTables SquareElevenChecks SquareTenRows SquareElevenFace Finset

def treeSum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, start => f start
  | h+1, start => treeSum f h start + treeSum f h (start+2^h)

theorem treeSum_eq (f : ℕ → ℕ) (h start : ℕ) :
    treeSum f h start = ∑ j ∈ range (2^h), f (start+j) := by
  induction h generalizing start with
  | zero => simp [treeSum]
  | succ h ih =>
    rw [treeSum, ih, ih, pow_succ, Nat.mul_two, sum_range_add]
    simp only [Nat.add_assoc]

theorem treeSum_group (f : ℕ → ℕ) (lo hi off : ℕ) :
    treeSum f (lo+hi) (off*2^lo) =
      treeSum (fun j ↦ treeSum f lo (j*2^lo)) hi off := by
  induction hi generalizing off with
  | zero => simp [treeSum]
  | succ hi ih =>
    rw [Nat.add_succ, treeSum, treeSum, ← ih, ← ih]
    rw [Nat.add_mul, pow_add, Nat.mul_comm (2^lo) (2^hi)]

def explicitCost (W : Witness) :=
  treeSum (fun i ↦ if i < 200035 then weight (record W i) else 0) 18 0

theorem explicitCost_eq (W : Witness) :
    explicitCost W = ∑ i : Index, rowWeight W i := by
  change explicitCost W = ∑ i : Fin 200035, (fun j : ℕ ↦ weight (record W j)) i.val
  rw [explicitCost, treeSum_eq, Fin.sum_univ_eq_sum_range (fun j ↦ weight (record W j))]
  simp only [zero_add]
  calc
    _ = ∑ i ∈ range 200035, (if i < 200035 then weight (record W i) else 0) := by
      symm
      apply sum_subset (range_mono (by norm_num))
      intro i _ hi
      exact if_neg (fun lt ↦ hi (mem_range.mpr lt))
    _ = _ := sum_congr rfl fun i hi ↦ if_pos (mem_range.mp hi)

def budget (W : Witness) :=
  common * rowSum (faceSum W.exterior.read) 111 + explicitCost W

end WeightedChains.DThree.SquareElevenBudget
