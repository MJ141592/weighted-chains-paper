import WeightedChains.DThree.CubeConcentration
import WeightedChains.ReflectedFinsets

/-!
# Separation from the antipodal family

Distance to a nonempty family is Hamming 1-Lipschitz. If the family is
separated from its bitwise reflection by at least `s`, then one of the two
families lies at distance at least `s / 2` from the mean of this observable.
Its sixth central moment therefore bounds the size of the family.
-/

namespace WeightedChains.DThree.AntipodalConcentration

open WeightedChains.Cube CubeConcentration Finset

private def distanceTo {n : ℕ} (E : Finset (Cube n 1)) (hE : E.Nonempty)
    (x : Cube n 1) : ℕ := E.inf' hE (hammingDistance x)

private theorem distanceTo_lipschitz {n : ℕ} (E : Finset (Cube n 1)) (hE : E.Nonempty)
    (x y : Cube n 1) :
    |(distanceTo E hE x : ℝ) - distanceTo E hE y| ≤ (hammingDistance x y : ℝ) := by
  have step (u v : Cube n 1) : (distanceTo E hE u : ℝ) ≤ hammingDistance u v + distanceTo E hE v := by
    obtain ⟨z, hz, hmin⟩ := E.exists_mem_eq_inf' hE (hammingDistance v)
    have bound : distanceTo E hE u ≤ hammingDistance u v + distanceTo E hE v := calc
      _ ≤ hammingDistance u z := inf'_le _ hz
      _ ≤ hammingDistance u v + hammingDistance v z := hammingDist_triangle u v z
      _ = _ := by rw [← hmin]; rfl
    exact_mod_cast bound
  have reverse := step y x
  rw [hammingDistance_comm y x] at reverse
  exact abs_le.mpr ⟨by linarith, by linarith [step x y]⟩

private theorem card_le_of_deviation {n s : ℕ} (f : Cube n 1 → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDistance x y : ℝ)) (A : Finset (Cube n 1))
    (hA : ∀ x ∈ A, (s : ℝ) ≤ |2 * (f x - mean f)|) :
    A.card * s ^ 6 ≤ 15 * n ^ 3 * 2 ^ n := by
  have pointwise (x : Cube n 1) (hx : x ∈ A) :
      (s : ℝ) ^ 6 ≤ 64 * (f x - mean f) ^ 6 := calc
    _ ≤ |2 * (f x - mean f)| ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hA x hx) _
    _ = _ := by rw [← abs_pow, abs_of_nonneg (by positivity), mul_pow]; norm_num
  have bound : (A.card : ℝ) * (s : ℝ) ^ 6 ≤ 64 * ∑ x, (f x - mean f) ^ 6 := calc
    _ = ∑ _x ∈ A, (s : ℝ) ^ 6 := by simp
    _ ≤ ∑ x ∈ A, 64 * (f x - mean f) ^ 6 := sum_le_sum pointwise
    _ ≤ ∑ x, 64 * (f x - mean f) ^ 6 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ ↦ by positivity)
    _ = _ := (mul_sum ..).symm
  have moment := sixtyfour_mul_sixth_moment_le f hf
  rw [mul_comm ((2 : ℝ) ^ n)] at moment
  exact_mod_cast bound.trans moment

/-- If every member of a Boolean cube family is at distance at least `s` from
the bitwise reflection of every member, its size times `s ^ 6` is at most
`15 * n ^ 3 * 2 ^ n`. -/
theorem card_mul_pow_six_le {n s : ℕ} (E : Finset (Cube n 1))
    (separated : ∀ x ∈ E, ∀ y ∈ E, s ≤ hammingDistance x (reflect y)) :
    E.card * s ^ 6 ≤ 15 * n ^ 3 * 2 ^ n := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  let f (x : Cube n 1) : ℝ := distanceTo E hE x
  by_cases high : (s : ℝ) ≤ 2 * mean f
  · apply card_le_of_deviation f (distanceTo_lipschitz E hE) E
    intro x hx
    have zero : distanceTo E hE x = 0 :=
      Nat.eq_zero_of_le_zero ((inf'_le (hammingDistance x) hx).trans_eq (hammingDist_self x))
    have hx₀ : f x = 0 := by simp [f, zero]
    exact le_trans (by linarith : (s : ℝ) ≤ -(2 * (f x - mean f))) (neg_le_abs _)
  · rw [← card_reflectFinset E]
    apply card_le_of_deviation f (distanceTo_lipschitz E hE) (reflectFinset E)
    intro x hx
    have far : s ≤ distanceTo E hE x := by
      refine le_inf' hE _ fun y hy ↦ ?_
      rw [hammingDistance_comm]
      simpa using separated y hy (reflect x) (mem_reflectFinset_iff.mp hx)
    have hx₁ : (s : ℝ) ≤ f x := Nat.cast_le.mpr far
    exact le_trans (by linarith : (s : ℝ) ≤ 2 * (f x - mean f)) (le_abs_self _)

end WeightedChains.DThree.AntipodalConcentration
