import WeightedChains.Preliminaries

/-!
# A sixth-moment bound on the Boolean cube

Averaging over one coordinate preserves the Hamming Lipschitz constant. The two
values on each edge differ from their average by opposite increments of magnitude
at most one half. Expanding their even powers gives simultaneous recurrences for
the second, fourth, and sixth central moments.
-/

namespace WeightedChains.DThree.CubeConcentration

open WeightedChains.Cube Finset

noncomputable section

/-- Uniform average over the Boolean cube. -/
def mean {n : ℕ} (f : Cube n 1 → ℝ) : ℝ := (∑ x, f x) / 2 ^ n

private def halve {n : ℕ} (f : Cube (n + 1) 1 → ℝ) (x : Cube n 1) : ℝ :=
  (f (Fin.cons 0 x) + f (Fin.cons 1 x)) / 2

private theorem mean_succ {n : ℕ} (f : Cube (n + 1) 1 → ℝ) :
    mean f = mean (halve f) := by
  have split_sum : (∑ x, f x) = ∑ x : Cube n 1, (f (Fin.cons 0 x) + f (Fin.cons 1 x)) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)).sum_comp f, Fintype.sum_prod_type]
    change (∑ a : Fin 2, ∑ x : Cube n 1, f (Fin.cons a x)) = _
    rw [Fin.sum_univ_two, sum_add_distrib]
  rw [mean, mean, split_sum, pow_succ]
  simp only [halve, ← sum_div, div_div, mul_comm (2 : ℝ)]

private theorem mean_const {n : ℕ} (a : ℝ) : mean (fun _ : Cube n 1 ↦ a) = a := by
  simp [mean, Cube, Fintype.card_pi]

private theorem mean_mono {n : ℕ} {f g : Cube n 1 → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ h x) (by positivity)

private theorem mean_add {n : ℕ} (f g : Cube n 1 → ℝ) :
    mean (fun x ↦ f x + g x) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

private theorem mean_mul_left {n : ℕ} (a : ℝ) (f : Cube n 1 → ℝ) :
    mean (fun x ↦ a * f x) = a * mean f := by
  simp [mean, ← mul_sum, mul_div_assoc]

private theorem distance_cons {n : ℕ} (a b : Fin 2) (x y : Cube n 1) :
    hammingDistance (Fin.cons a x : Cube (n + 1) 1) (Fin.cons b y) =
      (if a = b then 0 else 1) + hammingDistance x y := by
  simp only [hammingDistance, differingCoordinates, card_filter, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  by_cases h : a = b <;> simp [h]

private theorem halve_lipschitz {n : ℕ} (f : Cube (n + 1) 1 → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDistance x y : ℝ)) (x y : Cube n 1) :
    |halve f x - halve f y| ≤ (hammingDistance x y : ℝ) := by
  have edge (a : Fin 2) :
      |f (Fin.cons a x) - f (Fin.cons a y)| ≤ (hammingDistance x y : ℝ) := by
    simpa [distance_cons] using hf (Fin.cons a x) (Fin.cons a y)
  obtain ⟨lo₀, hi₀⟩ := abs_le.mp (edge 0)
  obtain ⟨lo₁, hi₁⟩ := abs_le.mp (edge 1)
  unfold halve
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem edge_bound {n : ℕ} (f : Cube (n + 1) 1 → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDistance x y : ℝ)) (x : Cube n 1) :
    |f (Fin.cons 0 x) - f (Fin.cons 1 x)| ≤ 1 := by
  have self : hammingDistance x x = 0 := by simp [hammingDistance, differingCoordinates]
  simpa [distance_cons, self] using hf (Fin.cons 0 x) (Fin.cons 1 x)

private theorem paired_powers (a b : ℝ) (hb : |b| ≤ 1) :
    ((a + b) ^ 2 + (a - b) ^ 2) / 2 ≤ a ^ 2 + 1 ∧
    ((a + b) ^ 4 + (a - b) ^ 4) / 2 ≤ a ^ 4 + 6 * a ^ 2 + 1 ∧
    ((a + b) ^ 6 + (a - b) ^ 6) / 2 ≤ a ^ 6 + 15 * a ^ 4 + 15 * a ^ 2 + 1 := by
  have bpow (p : ℕ) : b ^ p ≤ 1 := calc
    b ^ p ≤ |b ^ p| := le_abs_self _
    _ = |b| ^ p := abs_pow _ _
    _ ≤ 1 ^ p := pow_le_pow_left₀ (abs_nonneg _) hb _
    _ = 1 := one_pow _
  have mixed (u : ℝ) (hu : 0 ≤ u) (p : ℕ) : u * b ^ p ≤ u := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (bpow p) hu
  exact ⟨by linarith only [bpow 2],
    by linarith only [bpow 4, mixed (a ^ 2) (sq_nonneg a) 2],
    by linarith only [bpow 6, mixed (a ^ 2) (sq_nonneg a) 4,
      mixed (a ^ 4) (by positivity) 2]⟩

/-- Central moment after doubling the observable to make each signed increment
have magnitude at most one. -/
private def moment {n : ℕ} (p : ℕ) (f : Cube n 1 → ℝ) : ℝ :=
  mean fun x ↦ (2 * (f x - mean f)) ^ p

private theorem moment_step {n : ℕ} (f : Cube (n + 1) 1 → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDistance x y : ℝ)) :
    moment 2 f ≤ moment 2 (halve f) + 1 ∧
    moment 4 f ≤ moment 4 (halve f) + 6 * moment 2 (halve f) + 1 ∧
    moment 6 f ≤ moment 6 (halve f) + 15 * moment 4 (halve f) + 15 * moment 2 (halve f) + 1 := by
  let a (x : Cube n 1) := 2 * (halve f x - mean (halve f))
  let b (x : Cube n 1) := f (Fin.cons 0 x) - f (Fin.cons 1 x)
  have expanded (p : ℕ) : moment p f =
      mean (fun x ↦ ((a x + b x) ^ p + (a x - b x) ^ p) / 2) := by
    unfold moment
    rw [mean_succ]
    apply congrArg mean
    funext x
    change ((2 * (f (Fin.cons 0 x) - mean f)) ^ p + (2 * (f (Fin.cons 1 x) - mean f)) ^ p) / 2 = _
    rw [mean_succ f]
    have e₀ : 2 * (f (Fin.cons 0 x) - mean (halve f)) = a x + b x := by
      dsimp [a, b, halve]
      ring
    have e₁ : 2 * (f (Fin.cons 1 x) - mean (halve f)) = a x - b x := by
      dsimp [a, b, halve]
      ring
    rw [e₀, e₁]
  have h (x : Cube n 1) := paired_powers (a x) (b x) (edge_bound f hf x)
  refine ⟨?_, ?_, ?_⟩
  · rw [expanded]
    calc
      _ ≤ mean (fun x ↦ a x ^ 2 + 1) := mean_mono fun x ↦ (h x).1
      _ = _ := by rw [mean_add, mean_const]; rfl
  · rw [expanded]
    calc
      _ ≤ mean (fun x ↦ a x ^ 4 + 6 * a x ^ 2 + 1) := mean_mono fun x ↦ (h x).2.1
      _ = _ := by simp only [mean_add, mean_mul_left, mean_const]; rfl
  · rw [expanded]
    calc
      _ ≤ mean (fun x ↦ a x ^ 6 + 15 * a x ^ 4 + 15 * a x ^ 2 + 1) :=
        mean_mono fun x ↦ (h x).2.2
      _ = _ := by simp only [mean_add, mean_mul_left, mean_const]; rfl

private theorem moments_le {n : ℕ} (f : Cube n 1 → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDistance x y : ℝ)) :
    moment 2 f ≤ n ∧ moment 4 f ≤ 3 * (n : ℝ) ^ 2 ∧ moment 6 f ≤ 15 * (n : ℝ) ^ 3 := by
  induction n with
  | zero =>
    have singleton (x : Cube 0 1) : mean f = f x := by
      calc
        mean f = mean (fun _ : Cube 0 1 ↦ f x) :=
          congrArg mean (funext fun y ↦ congrArg f (Subsingleton.elim y x))
        _ = f x := mean_const _
    simp [moment, ← singleton, mean_const]
  | succ n ih =>
    obtain ⟨h₂, h₄, h₆⟩ := ih (halve f) (halve_lipschitz f hf)
    obtain ⟨s₂, s₄, s₆⟩ := moment_step f hf
    push_cast
    exact ⟨by linarith, by nlinarith, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

/-- A Hamming 1-Lipschitz function on the uniform Boolean cube has sixth
central moment at most `15 * n³ / 64`. -/
theorem sixtyfour_mul_sixth_moment_le {n : ℕ} (f : Cube n 1 → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDistance x y : ℝ)) :
    64 * (∑ x, (f x - mean f) ^ 6) ≤ (2 : ℝ) ^ n * (15 * (n : ℝ) ^ 3) := by
  have h := (moments_le f hf).2.2
  change (∑ x, (2 * (f x - mean f)) ^ 6) / (2 : ℝ) ^ n ≤ _ at h
  have scaled := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mp h
  rw [mul_comm ((2 : ℝ) ^ n)]
  simpa only [mul_pow, ← mul_sum, show (2 : ℝ) ^ 6 = 64 by norm_num] using scaled

/-- Unscaled sixth-moment bound. -/
theorem sixth_moment_le {n : ℕ} (f : Cube n 1 → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDistance x y : ℝ)) :
    (∑ x, (f x - mean f) ^ 6) ≤ (2 : ℝ) ^ n * (15 * (n : ℝ) ^ 3) := by
  have nonneg : 0 ≤ ∑ x, (f x - mean f) ^ 6 := sum_nonneg fun _ _ ↦ by positivity
  linarith [sixtyfour_mul_sixth_moment_le f hf]

end

end WeightedChains.DThree.CubeConcentration
