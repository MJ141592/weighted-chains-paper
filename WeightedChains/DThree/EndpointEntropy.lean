import Mathlib.Tactic

/-! Integer estimates in the endpoint entropy proof at slope 121/50. -/

namespace WeightedChains.DThree.EndpointEntropy

set_option exponentiation.threshold 25000
set_option maxRecDepth 20000

/-- Clearing denominators after exponentiating a multinomial entropy
inequality. The bonus accounts for threes in fixed positions. -/
def rate (w z a s bonusNum bonusDen : ℕ) : Prop :=
  320 * (w^w * z^z * a^a)^2 * (800-s)^(800-s) * (968^968)^3 * bonusDen <
  ((w+z+a)^(w+z+a))^2 * 800^800 * (968-s)^(968-s) * (84^84 * 884^884)^2 * bonusNum

def bonusNum : ℕ := 60^60 * 13^4
def bonusDen : ℕ := 4^4 * 56^56 * 55^4

theorem small_lower : rate 88 35 235 144 1 1 := Nat.blt_eq.mp (by rfl)
theorem small_upper : rate 64 89 205 144 1 1 := Nat.blt_eq.mp (by rfl)
theorem large_lower : rate 88 34 236 168 bonusNum bonusDen := Nat.blt_eq.mp (by rfl)
theorem large_upper : rate 64 89 205 168 bonusNum bonusDen := Nat.blt_eq.mp (by rfl)

private theorem pow_step (k j : ℕ) (hj : 2*j ≤ k+1) :
    (k+1)^j ≤ 2*k^j := by
  have hj' : 2*(j:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hj
  have pos : (0 : ℝ) < k+1 := by positivity
  have b : -(2:ℝ) ≤ -1/((k:ℝ)+1) := by
    apply (le_div_iff₀ pos).mpr
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have h := one_add_mul_le_pow b j
  have eq : 1 + -1/((k:ℝ)+1) = k/((k:ℝ)+1) := by field_simp; ring
  rw [eq, div_pow] at h
  have half : (1:ℝ)/2 ≤ 1 + (j:ℝ)*(-1/((k:ℝ)+1)) := by
    field_simp
    linarith
  have hh := (le_div_iff₀ (pow_pos pos j)).mp (half.trans h)
  exact_mod_cast (show ((k:ℝ)+1)^j ≤ 2*(k:ℝ)^j by linarith only [hh])

/-- Raising the final deficit-to-toll inequality to the 400th power
removes its fractional exponents. It is strict at every k >= 8000. -/
theorem dominates {k : ℕ} (hk : 8000 ≤ k) : 2^21600 * k^3400 < 320^k := by
  induction k, hk using Nat.le_induction with
  | base => exact Nat.blt_eq.mp (by rfl)
  | succ n hn ih =>
    calc
      2^21600 * (n+1)^3400 ≤ 2^21600 * (2*n^3400) := Nat.mul_le_mul_left _ (pow_step n 3400 (by omega))
      _ = (2^21600 * n^3400) * 2 := by ac_rfl
      _ < 320^n * 2 := Nat.mul_lt_mul_of_pos_right ih (by norm_num)
      _ ≤ 320^n * 320 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 320^(n+1) := (pow_succ _ _).symm

end WeightedChains.DThree.EndpointEntropy
