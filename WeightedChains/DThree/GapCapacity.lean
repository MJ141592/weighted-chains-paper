import WeightedChains.Preliminaries

/-!
# Reaching a full layer from a gap in the four-letter cube

Maximising the rank reachable in at most `k` coordinates means filling the
smallest digits first. A point shielded from the next occupied layer must
therefore lie close to the outer end of the gap and have few zeros.
-/

namespace WeightedChains.DThree

open WeightedChains.Cube Finset

/-- A coordinate interval meets each rank between its endpoints. -/
theorem exists_at_offset {n d : ℕ} {x z : Cube n d} (hxz : x ≤ z) (g : ℕ)
    (h : rank x + g ≤ rank z) :
    ∃ y, x ≤ y ∧ y ≤ z ∧ rank y = rank x + g := by
  induction g with
  | zero => exact ⟨x, le_rfl, hxz, by simp⟩
  | succ g ih =>
    obtain ⟨u, hxu, huz, hu⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, u i < z i := by
      by_contra! hle
      have heq : u = z := le_antisymm huz hle
      rw [heq] at hu
      omega
    let v : Cube n d := Function.update u i ⟨(u i).val + 1, by
      have ha : (u i).val < (z i).val := hi
      have hb := (z i).isLt
      omega⟩
    have huv : u ≤ v := by
      intro j
      by_cases hj : j = i
      · subst j; simp [v, Fin.le_def]
      · simp [v, Function.update_of_ne hj]
    have hvz : v ≤ z := by
      intro j
      by_cases hj : j = i
      · subst j; simpa [v, Fin.le_def] using hi
      · simpa [v, Function.update_of_ne hj] using huz j
    have heq (j) : (v j).val = (u j).val + if j = i then 1 else 0 := by
      by_cases hj : j = i <;> simp [v, hj]
    refine ⟨v, hxu.trans huv, hvz, ?_⟩
    have : rank v = rank u + 1 := by simp [rank, heq, sum_add_distrib]
    omega

private def fill {n : ℕ} (x : Cube n 3) (I : Finset (Fin n)) : Cube n 3 :=
  fun i ↦ if i ∈ I then 3 else x i

private theorem reachable_of_fill {n R k : ℕ} {x : Cube n 3} {I : Finset (Fin n)}
    (hI : I.card = k) (hx : rank x ≤ R) (hf : R ≤ rank (fill x I)) :
    ∃ y, x ≤ y ∧ rank y = R ∧ hammingDistance x y ≤ k := by
  have hle : x ≤ fill x I := by
    intro i
    by_cases hi : i ∈ I
    · simpa [fill, hi, Fin.le_def] using Nat.le_of_lt_succ (x i).isLt
    · simp [fill, hi]
  obtain ⟨y, hxy, hyf, hy⟩ := exists_at_offset hle (R - rank x) (by omega)
  refine ⟨y, hxy, by omega, hI ▸ ?_⟩
  apply card_le_card
  intro i hi
  by_contra hnot
  have hback : y i ≤ x i := by simpa [fill, hnot] using hyf i
  exact (mem_filter.mp hi).2 (le_antisymm (hxy i) hback)

/-- A word can reach the target if each of the three bounds holds. They
correspond to the `k` smallest entries ending among zeros, ones, or larger
digits, respectively. -/
theorem reachable_rank {n k R : ℕ} (x : Cube n 3) (hk : k ≤ n)
    (hstart : rank x ≤ R) (hzero : R ≤ rank x + 3 * k)
    (hone : R ≤ rank x + typeOf x 0 + 2 * k) (htwo : R ≤ 2 * n + k) :
    ∃ y, x ≤ y ∧ rank y = R ∧ hammingDistance x y ≤ k := by
  let Z := univ.filter (fun i ↦ x i = 0)
  let L := univ.filter (fun i ↦ (x i).val ≤ 1)
  have hZL : Z ⊆ L := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hi).2]; norm_num⟩
  by_cases hz : k ≤ Z.card
  · obtain ⟨I, hI, hc⟩ := exists_subset_card_eq hz
    apply reachable_of_fill hc hstart
    have h (i) : (fill x I i).val = (x i).val + if i ∈ I then 3 else 0 := by
      by_cases hi : i ∈ I
      · simp [fill, hi, (mem_filter.mp (hI hi)).2]
      · simp [fill, hi]
    simpa [rank, h, sum_add_distrib, hc, Nat.mul_comm k 3] using hzero
  by_cases hl : k ≤ L.card
  · obtain ⟨I, hzi, hil, hc⟩ := exists_subsuperset_card_eq hZL (by omega) hl
    apply reachable_of_fill hc hstart
    have h (i) : (fill x I i).val = (x i).val +
        (if i ∈ I then 2 else 0) + (if x i = 0 then 1 else 0) := by
      by_cases hi : i ∈ I
      · have hv := (mem_filter.mp (hil hi)).2
        by_cases h0 : x i = 0
        · simp [fill, hi, h0]
        · have hn : (x i).val ≠ 0 := fun hh ↦ h0 (Fin.ext hh)
          simp only [fill, hi, if_true, h0, if_false, add_zero]
          change 3 = (x i).val + 2
          omega
      · have hn : x i ≠ 0 := fun h0 ↦ hi (hzi (mem_filter.mpr ⟨mem_univ _, h0⟩))
        simp [fill, hi, hn]
    simpa [rank, typeOf, h, sum_add_distrib, hc, Nat.mul_comm k 2, Nat.add_right_comm] using hone
  · obtain ⟨I, hli, _, hc⟩ := exists_subsuperset_card_eq (subset_univ L) (by omega)
      (by simpa using hk : k ≤ (univ : Finset (Fin n)).card)
    apply reachable_of_fill hc hstart
    have h (i) : 2 + (if i ∈ I then 1 else 0) ≤ (fill x I i).val := by
      by_cases hi : i ∈ I
      · norm_num [fill, hi]
      · have hn : ¬ (x i).val ≤ 1 := fun hh ↦ hi (hli (mem_filter.mpr ⟨mem_univ _, hh⟩))
        simp [fill, hi]
        omega
    have hsum := sum_le_sum (s := univ) (fun i _ ↦ h i)
    apply htwo.trans
    simpa [rank, sum_add_distrib, hc, Nat.mul_comm n 2] using hsum

/-- With the full inner layer retained, an insertion in the preceding gap
satisfies a bound on its rank plus its number of zeros. -/
theorem rank_add_zeros_le_of_full_layer {n k r : ℕ} {B : Finset (Cube n 3)}
    (hk : k ≤ n) (hmid : 2 * (r + 3 * k + 1) ≤ 3 * n + 1)
    (hfull : ∀ y, rank y = r + 3 * k + 1 → y ∈ B)
    (hsep : KSeparated (B : Set (Cube n 3)) k)
    {x : Cube n 3} (hx : x ∈ B) (hr : r < rank x) (hbelow : rank x < r + 3 * k + 1) :
    rank x + typeOf x 0 ≤ r + k := by
  by_contra! hbad
  obtain ⟨y, hxy, hy, hd⟩ := reachable_rank (R := r + 3 * k + 1) x hk
    (by omega) (by omega) (by omega) (by omega)
  exact hd.not_gt (hsep hx (hfull y hy) hxy (fun he ↦ by rw [he] at hbelow; omega))

/-- Each coordinate contributes at least one to rank plus the zero count. -/
theorem dimension_le_rank_add_zeros {n : ℕ} (x : Cube n 3) :
    n ≤ rank x + typeOf x 0 := by
  have h (i : Fin n) : 1 ≤ (x i).val + if x i = 0 then 1 else 0 := by
    by_cases h0 : x i = 0
    · simp [h0]
    · have hn : (x i).val ≠ 0 := fun he ↦ h0 (Fin.ext he)
      simp [h0]
      omega
  have ht := sum_le_sum (s := univ) (fun i _ ↦ h i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_one, sum_add_distrib] at ht
  simpa only [rank, typeOf, card_filter, Nat.cast_id] using ht

/-- If the dimension exceeds the gap's capacity, retaining the inner layer
rules out every word in the open gap. -/
theorem gap_empty_of_full_layer {n k r : ℕ} {B : Finset (Cube n 3)}
    (hk : k ≤ n) (hmid : 2 * (r + 3 * k + 1) ≤ 3 * n + 1) (hn : r + k < n)
    (hfull : ∀ y, rank y = r + 3 * k + 1 → y ∈ B)
    (hsep : KSeparated (B : Set (Cube n 3)) k) {x : Cube n 3} (hx : x ∈ B) :
    rank x ≤ r ∨ r + 3 * k + 1 ≤ rank x := by
  by_contra! hh
  have := rank_add_zeros_le_of_full_layer hk hmid hfull hsep hx hh.1 hh.2
  have := dimension_le_rank_add_zeros x
  omega

end WeightedChains.DThree
