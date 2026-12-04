import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical estimates for linearly many diagonals

The proof for `2 * k ≤ n ≤ 2.01 * k` compares the total cost of the
coordinate faces with the deficit on a terminal antichain. It also
compares a central binomial gap with a tail probability. The estimates
below apply throughout the range starting at separation 600.
-/

namespace WeightedChains.DThree.DiagonalEstimates

open Real

private theorem integer_exp_lower (m : ℕ) : (2.718 : ℝ) ^ m ≤ exp (m : ℝ) := by
  calc
    _ ≤ exp 1 ^ m := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) exp_one_gt_d9.le) m
    _ = _ := by rw [← exp_nat_mul, mul_one]

/-- Extend a polynomial-exponential comparison at 600 using `1 + x ≤ exp x`. -/
private theorem extend_bound {C rate : ℝ} {d k : ℕ} (hC : 0 ≤ C)
    (base : C * 600 ^ d < exp (rate * 600)) (growth : (d : ℝ) ≤ 600 * rate)
    (hk : 600 ≤ k) : C * (k : ℝ) ^ d < exp (rate * k) := by
  have large : (600 : ℝ) ≤ k := by exact_mod_cast hk
  have scale : (k : ℝ) ≤ 600 * exp ((k - 600) / 600) := by
    linarith only [add_one_le_exp (((k : ℝ) - 600) / 600)]
  calc
    C * (k : ℝ) ^ d ≤ C * (600 * exp ((k - 600) / 600)) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) scale d) hC
    _ = (C * 600 ^ d) * exp (d * ((k - 600) / 600)) := by
      rw [mul_pow, exp_nat_mul, mul_assoc]
    _ < exp (rate * 600) * exp (d * ((k - 600) / 600)) :=
      mul_lt_mul_of_pos_right base (exp_pos _)
    _ = exp (rate * 600 + d * ((k - 600) / 600)) := by rw [exp_add]
    _ ≤ exp (rate * k) := by
      apply exp_le_exp.mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr growth) (sub_nonneg.mpr large)]

/-- The polynomial factor in the accumulated face error costs at most
`0.030 * k` in the exponent. -/
theorem face_prefactor {k : ℕ} (hk : 600 ≤ k) :
    140 * (k : ℝ) ^ 2 < exp (0.030 * k) := by
  apply extend_bound (by norm_num) _ (by norm_num) hk
  calc
    140 * (600 : ℝ) ^ 2 < 2.718 ^ 18 := by norm_num
    _ ≤ exp (18 : ℕ) := integer_exp_lower 18
    _ = _ := by norm_num

/-- The polynomial loss in converting missed middle edges into terminal
deficit costs at most `0.121 * k` in the exponent. -/
theorem middle_edge_prefactor {k : ℕ} (hk : 600 ≤ k) :
    5 * (k : ℝ) ^ 11 < exp (0.121 * k) := by
  apply extend_bound (by norm_num) _ (by norm_num) hk
  calc
    5 * (600 : ℝ) ^ 11 < 2.718 ^ 72 := by norm_num
    _ ≤ exp (72 : ℕ) := integer_exp_lower 72
    _ ≤ _ := exp_le_exp.mpr (by norm_num)

/-- This is the central-gap comparison after dividing by the common
binomial factor `2 ^ N`. -/
theorem strip_gap_factor {k N : ℕ} (hk : 600 ≤ k) (width : (N : ℝ) ≤ 2.01 * k) :
    exp (-0.04 * k) < (2 : ℝ) ^ (-0.02 * (k : ℝ)) / ((N : ℝ) + 1) ^ 2 := by
  have large : (600 : ℝ) ≤ k := by exact_mod_cast hk
  have base : (2.02 : ℝ) ^ 2 * 600 ^ 2 < exp (0.026 * 600) := calc
    _ < 2.718 ^ 15 := by norm_num
    _ ≤ exp (15 : ℕ) := integer_exp_lower 15
    _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have poly := extend_bound (by positivity) base (by norm_num) hk
  have size : (N : ℝ) + 1 ≤ 2.02 * k := by linarith
  have gap : ((N : ℝ) + 1) ^ 2 < exp (0.026 * k) := calc
    _ ≤ (2.02 * (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) size 2
    _ = (2.02 : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_pow ..
    _ < _ := poly
  apply (lt_div_iff₀ (by positivity)).mpr
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ < exp (-0.04 * k) * exp (0.026 * k) :=
      mul_lt_mul_of_pos_left gap (exp_pos _)
    _ = exp (-0.04 * k + 0.026 * k) := by rw [exp_add]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have logBound : log 2 ≤ 0.7 := log_two_lt_d9.le.trans (by norm_num)
      nlinarith only [mul_nonneg (sub_nonneg.mpr logBound) (Nat.cast_nonneg k)]

end WeightedChains.DThree.DiagonalEstimates
