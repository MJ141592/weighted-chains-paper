import WeightedChains.DThree.DeepFaces.Terminal
import Mathlib.Algebra.Order.Chebyshev

/-! A quantitative lower bound for the drop below the middle rank in even
dimension, obtained from the squared differences of the half-dimensional profile. -/

namespace WeightedChains.DThree.EvenMiddleGap

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
open WeightedChains.DThree.Diagonal (size total size_nonneg size_up size_symm card_size size_pos antichain)
noncomputable section

private theorem sum_by_rank (h : ℕ) (f : ℕ → ℝ) :
    (∑ x : Word h, f (rank x)) = ∑ i ∈ range (3*h+1), size h i * f i := by
  symm
  unfold size total
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have mem : rank x ∈ range (3*h+1) := mem_range.mpr (by have := rank_le x; omega)
  simp only [Int.ofNat_inj, ite_mul, one_mul, zero_mul, sum_ite_eq, if_pos mem]

private theorem convolution (h : ℕ) (r : ℤ) :
    size (2*h) r = ∑ i ∈ range (3*h+1), size h i * size h (r-i) := by
  rw [show 2*h = h+h by omega]
  calc
    _ = ∑ x : Word h, size h (r-rank x) := by
      unfold size total
      rw [(standard h h).sum_eq]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      simp only [Blocks.rank_eq, Nat.cast_add]
      split_ifs <;> first | rfl | omega
    _ = _ := sum_by_rank h (fun i ↦ size h (r-i))

private theorem center_square (h : ℕ) :
    size (2*h) (3*(h : ℤ)) = ∑ i ∈ range (3*h+1), (size h i)^2 := by
  rw [convolution]
  exact sum_congr rfl fun i _ ↦ by rw [size_symm, pow_two]

private theorem neighbor_product (h : ℕ) :
    size (2*h) (3*(h : ℤ)-1) = ∑ i ∈ range (3*h+1), size h i * size h (i+1 : ℕ) := by
  rw [convolution]
  apply sum_congr rfl
  intro i _
  rw [show 3*(h : ℤ)-1-i = 3*(h : ℤ)-(i+1 : ℕ) by omega, size_symm]

private def padded (h i : ℕ) := size h ((i : ℤ)-1)

private theorem padded_succ (h i : ℕ) : padded h (i+1) = size h i := by simp [padded]

private theorem padded_zero (h : ℕ) : padded h 0 = 0 := by
  have neg (x : Word h) : (rank x : ℤ) ≠ -1 := by omega
  simp [padded, size, total, neg]

private theorem padded_last (h : ℕ) : padded h (3*h+1+1) = 0 := by
  rw [padded_succ, show ((3*h+1 : ℕ) : ℤ) = 3*(h : ℤ)-(-1) by omega, size_symm]
  simpa [padded] using padded_zero h

private theorem difference_energy (f : ℕ → ℝ) (L : ℕ) (start : f 0 = 0) (finish : f (L+1) = 0) :
    (∑ i ∈ range (L+1), (f (i+1) - f i)^2) =
      2 * ((∑ i ∈ range L, (f (i+1))^2) - ∑ i ∈ range L, f (i+1) * f (i+2)) := by
  have next : (∑ i ∈ range (L+1), (f (i+1))^2) = ∑ i ∈ range L, (f (i+1))^2 := by
    rw [sum_range_succ, finish]
    simp
  have prev : (∑ i ∈ range (L+1), (f i)^2) = ∑ i ∈ range L, (f (i+1))^2 := by
    rw [sum_range_succ', start]
    simp
  have pair : (∑ i ∈ range (L+1), f i * f (i+1)) = ∑ i ∈ range L, f (i+1) * f (i+2) := by
    rw [sum_range_succ', start]
    simp
  calc
    _ = (∑ i ∈ range (L+1), (f (i+1))^2) + (∑ i ∈ range (L+1), (f i)^2) -
        2 * ∑ i ∈ range (L+1), f i * f (i+1) := by
      rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    _ = _ := by rw [next, prev, pair]; ring

/-- Twice the even central rank drop is the sum of the squares of all
successive differences in the zero-extended half-dimensional rank profile. -/
theorem middle_energy (h : ℕ) :
    2 * (size (2*h) (3*(h : ℤ)) - size (2*h) (3*(h : ℤ)-1)) =
      ∑ i ∈ range (3*h+2), (size h i - size h ((i : ℤ)-1))^2 := by
  rw [center_square, neighbor_product]
  have two (i : ℕ) : padded h (i+2) = size h (i+1 : ℕ) := padded_succ h (i+1)
  have identity := difference_energy (padded h) (3*h+1) (padded_zero h) (padded_last h)
  simp only [two, padded_succ] at identity
  simpa only [padded, show 3*h+1+1 = 3*h+2 by omega] using identity.symm

private theorem squares_le_energy (f : ℕ → ℝ) (L : ℕ) (start : f 0 = 0) :
    (∑ i ∈ range L, (f (i+1))^2) ≤
      (L : ℝ)^2 * ∑ i ∈ range (L+1), (f (i+1) - f i)^2 := by
  let d (i : ℕ) := f (i+1) - f i
  let energy := ∑ j ∈ range (L+1), (d j)^2
  have point (i : ℕ) (hi : i ∈ range L) : (f (i+1))^2 ≤ L * energy := by
    have cs := sq_sum_le_card_mul_sum_sq (s := range (i+1)) (f := d)
    have tel : (∑ j ∈ range (i+1), d j) = f (i+1) := by
      simpa only [start, sub_zero] using sum_range_sub f (i+1)
    rw [tel, card_range] at cs
    have limit : i+1 ≤ L := mem_range.mp hi
    have sub : (∑ j ∈ range (i+1), (d j)^2) ≤ energy :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ ↦ sq_nonneg (d j))
    exact cs.trans (mul_le_mul (by exact_mod_cast limit) sub
      (sum_nonneg (fun j _ ↦ sq_nonneg (d j))) (by positivity))
  have bound := sum_le_sum (s := range L) (fun i hi ↦ point i hi)
  simpa only [sum_const, card_range, nsmul_eq_mul, pow_two, mul_assoc, energy, d] using bound

/-- In dimension `2h` the relative drop immediately below the unique middle is
at least the reciprocal of `2(3h+1)²`. The inequality also holds at `h = 0`. -/
theorem middle_gap (h : ℕ) :
    size (2*h) (3*(h : ℤ)) ≤ 2 * (3*(h : ℝ)+1)^2 *
      (size (2*h) (3*(h : ℤ)) - size (2*h) (3*(h : ℤ)-1)) := by
  have bound := squares_le_energy (padded h) (3*h+1) (padded_zero h)
  simp only [padded_succ] at bound
  simp only [padded, show 3*h+1+1 = 3*h+2 by omega] at bound
  have coeff : ((3*h+1 : ℕ) : ℝ) = 3*(h : ℝ)+1 := by push_cast; ring
  rw [← center_square, ← middle_energy h, coeff] at bound
  linarith only [bound]

private theorem center_pos (h : ℕ) : 0 < size (2*h) (3*(h : ℤ)) := by
  simpa using (size_pos (n := 2*h) (r := 3*h) (by omega))

/-- Relative form of the even middle-rank gap. -/
theorem relative_gap (h : ℕ) :
    1 / (2 * (3*(h : ℝ)+1)^2) ≤
      (size (2*h) (3*(h : ℤ)) - size (2*h) (3*(h : ℤ)-1)) / size (2*h) (3*(h : ℤ)) := by
  apply (div_le_div_iff₀ (by positivity) (center_pos h)).mpr
  rw [one_mul]
  exact (middle_gap h).trans_eq (mul_comm _ _)

private theorem off_center (h : ℕ) {r : ℤ} (ne : r ≠ 3*(h : ℤ)) :
    size (2*h) r ≤ size (2*h) (3*(h : ℤ)-1) := by
  have rise {a b : ℤ} (le : a ≤ b) (below : b < 3*(h : ℤ)) : size (2*h) a ≤ size (2*h) b := by
    obtain ⟨i, rfl⟩ := Int.le.dest le
    induction i with
    | zero => simp
    | succ i ih =>
      apply (ih (by omega) (by omega)).trans
      simpa only [Nat.cast_succ, add_assoc] using size_up (2*h) (a+i) (by omega)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact rise (by omega) (by omega)
  · rw [← size_symm (2*h) r]
    exact rise (by omega) (by omega)

/-- Every omitted central word in an even-dimensional terminal antichain
contributes at least `1/(2(3h+1)²)` to its cardinality deficit. -/
theorem antichain_holes (h : ℕ) (F : Finset (Word (2*h))) (af : antichain F) :
    ((rankLayer (2*h) (3*h) \ F).card : ℝ) ≤
      2 * (3*(h : ℝ)+1)^2 * (size (2*h) (3*(h : ℤ)) - F.card) := by
  let C := rankLayer (2*h) (3*h)
  let W := size (2*h) (3*(h : ℤ))
  let V := size (2*h) (3*(h : ℤ)-1)
  let K := 2 * (3*(h : ℝ)+1)^2
  have width : W = C.card := by simpa [W, C] using card_size (2*h) (3*h)
  have part : (F.filter (fun x ↦ rank x = 3*h)).card + (C \ F).card = C.card := by
    have same : F.filter (fun x ↦ rank x = 3*h) = C ∩ F := by ext x; simp [C, rankLayer, and_comm]
    rw [same, card_inter_add_card_sdiff]
  have neighbor : V ≤ W := by
    simpa [V, W] using size_up (2*h) (3*(h : ℤ)-1) (by omega)
  have loss := DeepFaces.terminal_loss F af (fun x ↦ rank x = 3*h)
    (w := W) (v := V) (h := ((C \ F).card : ℝ)) (center_pos h) (size_nonneg ..) neighbor
    (fun x _ eq ↦ by rw [eq]; simp [W])
    (fun x _ ne ↦ off_center h (by omega))
    (by rw [width, ← Nat.cast_add, part])
  change ((C \ F).card : ℝ) ≤ K * (W - F.card)
  rw [mul_comm K (W-F.card)]
  apply (div_le_iff₀ (by dsimp [K]; positivity)).mp
  calc
    _ = ((C \ F).card : ℝ) * (1/K) := by ring
    _ ≤ ((C \ F).card : ℝ) * ((W-V)/W) :=
      mul_le_mul_of_nonneg_left (relative_gap h) (by positivity)
    _ ≤ _ := by rwa [← mul_div_assoc]

end
end WeightedChains.DThree.EvenMiddleGap
