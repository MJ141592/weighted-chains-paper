import WeightedChains.DThree.FibreTypes

/-! Rank-only fibre weights cannot meet the weak central and outside price
requirements at the critical square of side four. -/
namespace WeightedChains.DThree.RankSlack
open WeightedChains.DThree.FibreTypes WeightedChains.DThree.Diagonal Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def reciprocal (s : ℕ) : ℕ :=
  [13640,3410,1364,682,440,341,310,341,440,682,1364,3410,13640][s]?.getD 0

private theorem clear_width (s : ℕ) (hs : s ≤ 12) :
    (reciprocal s : ℝ) * size 4 s = 13640 := by
  have table : (List.range 13).all (fun r ↦ reciprocal r * (rankLayer 4 r).card == 13640) = true := rfl
  have hit := beq_iff_eq.mp (List.all_eq_true.mp table s (List.mem_range.mpr (by omega)))
  rw [card_size]
  exact_mod_cast hit

private def multiplicity (t u : Counts) : ℕ :=
  (∏ i, (t i).choose (u i)) * reciprocal (typeRank u)

private def coefficient (t : Counts) (h : ℕ) : ℕ :=
  ∑ u ∈ profiles 4, if typeRank (t-u)=h then multiplicity t u else 0

private def C : Counts := quad 0 8 8 0
private def D : Counts := quad 1 7 7 1
private def O : Counts := quad 0 7 9 0
private def P : Counts := quad 0 9 7 0

private theorem local_comparison (h : ℕ) (hh : h ≤ 25) :
    71 * (coefficient O h + coefficient P h) ≤ 72 * coefficient C h + 68 * coefficient D h := by
  have table : (List.range 26).all (fun r ↦ Nat.ble
      (71 * (coefficient O r + coefficient P r)) (72 * coefficient C r + 68 * coefficient D r)) = true := rfl
  exact Nat.ble_eq.mp (List.all_eq_true.mp table h (List.mem_range.mpr (by omega)))

private theorem price_eq (t : Counts) (ht : typeRank t ≤ 25) (L : ℕ → ℝ) :
    typePrice 4 (fun v ↦ L (typeRank v)) t * 13640 =
      ∑ h ∈ range 26, (coefficient t h : ℝ) * L h := by
  classical
  have hits (u : Counts) (_ : u ∈ profiles 4) : typeRank (t-u) ∈ range 26 := by
    apply mem_range.mpr
    have lo : typeRank (t-u) ≤ typeRank t :=
      sum_le_sum fun i _ ↦ Nat.mul_le_mul_left i.val (Nat.sub_le (t i) (u i))
    omega
  have step (u : Counts) (hu : u ∈ profiles 4) :
      (∏ d, ((t d).choose (u d) : ℝ)) *
        (L (typeRank (t-u)) / size 4 (typeRank u)) * 13640 =
      (multiplicity t u : ℝ) * L (typeRank (t-u)) := by
    have mass : u 0+u 1+u 2+u 3=4 := (Fin.sum_univ_four u).symm.trans (mem_filter.mp hu).2
    have cap : typeRank u ≤ 12 := by simp [typeRank,Fin.sum_univ_four]; omega
    have clear := clear_width (typeRank u) cap
    have pos : size 4 (typeRank u) ≠ 0 := fun eq ↦ by rw [eq,mul_zero] at clear; norm_num at clear
    simp only [multiplicity,Nat.cast_mul,Nat.cast_prod]
    field_simp [pos]
    linear_combination (-(∏ d, ((t d).choose (u d) : ℝ)) * L (typeRank (t-u))) * clear
  calc
    _ = ∑ u ∈ profiles 4, (multiplicity t u : ℝ) * L (typeRank (t-u)) := by
      rw [typePrice,sum_mul]; exact sum_congr rfl step
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hits]
      apply sum_congr rfl; intro h _
      simp only [coefficient,Nat.cast_sum,← sum_filter,sum_mul]
      exact sum_congr rfl fun u h' ↦ congrArg ((multiplicity t u : ℝ) * ·)
        (congrArg L (mem_filter.mp h').2)

/-- With arbitrary nonnegative exterior-rank multipliers, if both central
types cost at most one, the mean coverage of these two outside types is
at most 70/71. This allows central singleton corrections of any size. -/
theorem outside_mean_le (L : ℕ → ℝ) (positive : ∀ h, 0 ≤ L h)
    (c : typePrice 4 (fun v ↦ L (typeRank v)) (quad 0 8 8 0) ≤ 1)
    (d : typePrice 4 (fun v ↦ L (typeRank v)) (quad 1 7 7 1) ≤ 1) :
    (typePrice 4 (fun v ↦ L (typeRank v)) (quad 0 7 9 0) +
     typePrice 4 (fun v ↦ L (typeRank v)) (quad 0 9 7 0)) / 2 ≤ 70/71 := by
  let H (t : Counts) := typePrice 4 (fun v ↦ L (typeRank v)) t
  have bounds : 71 * (H O * 13640 + H P * 13640) ≤ 72 * (H C * 13640) + 68 * (H D * 13640) := by
    dsimp only [H]
    rw [price_eq O (by exact Nat.ble_eq.mp rfl),price_eq P (by exact Nat.ble_eq.mp rfl),
      price_eq C (by exact Nat.ble_eq.mp rfl),price_eq D (by exact Nat.ble_eq.mp rfl),
      ← sum_add_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro h hh
    have coeff : (71:ℝ) * (coefficient O h + coefficient P h) ≤
        72 * coefficient C h + 68 * coefficient D h := by exact_mod_cast local_comparison h (by have := mem_range.mp hh; omega)
    calc
      _ = (71 * (coefficient O h + coefficient P h : ℝ)) * L h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right coeff (positive h)
      _ = _ := by ring
  change H C ≤ 1 at c
  change H D ≤ 1 at d
  change (H O + H P)/2 ≤ 70/71
  linarith

private theorem monotone_price (f g : Counts → ℝ) (h : ∀ v, f v ≤ g v) (t : Counts) :
    typePrice 4 f t ≤ typePrice 4 g t := by
  apply sum_le_sum
  intro u _
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (h _) (size_nonneg ..)) (by positivity)

private theorem scale_price (R : ℝ) (f : Counts → ℝ) (t : Counts) :
    typePrice 4 (fun v ↦ R * f v) t = R * typePrice 4 f t := by
  unfold typePrice
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  ring

/-- Even when the exterior weights depend on the full type, a uniform
multiplicative spread less than 71/70 above a rank-only lower envelope
cannot meet both outside and both central inequalities. -/
theorem required_spread (L : ℕ → ℝ) (positive : ∀ h, 0 ≤ L h) (w : Counts → ℝ)
    {R : ℝ} (hr : 0 ≤ R) (lo : ∀ v, L (typeRank v) ≤ w v)
    (hi : ∀ v, w v ≤ R * L (typeRank v))
    (center₁ : typePrice 4 w (quad 0 8 8 0) ≤ 1) (center₂ : typePrice 4 w (quad 1 7 7 1) ≤ 1)
    (outside₁ : 1 ≤ typePrice 4 w (quad 0 7 9 0)) (outside₂ : 1 ≤ typePrice 4 w (quad 0 9 7 0)) :
    71/70 ≤ R := by
  let f (v : Counts) := L (typeRank v)
  have mean := outside_mean_le L positive ((monotone_price f w lo _).trans center₁)
    ((monotone_price f w lo _).trans center₂)
  have bound (t : Counts) : typePrice 4 w t ≤ R * typePrice 4 f t :=
    (monotone_price w _ hi t).trans_eq (scale_price R f t)
  change (typePrice 4 f O + typePrice 4 f P) / 2 ≤ 70/71 at mean
  have a := outside₁.trans (bound O)
  have b := outside₂.trans (bound P)
  have upper := mul_le_mul_of_nonneg_left mean hr
  linarith

end WeightedChains.DThree.RankSlack
