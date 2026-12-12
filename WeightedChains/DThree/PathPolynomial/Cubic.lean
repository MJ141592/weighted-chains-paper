import WeightedChains.DThree.PathPolynomial.Block

/-!
# The four-letter conjecture for n ≥ k + 1 + 256 k² (k+3)

Reserve k+1 coordinates for recognition. Each additional block of
64 k² coordinates contracts the discrepancy by 7/16. Four k plus
twelve blocks suffice, including for the two central residues at a tie.
-/
namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube Eventual Finset
noncomputable section

private theorem initial_blocks {k : ℕ} (hk : 2 ≤ k) :
    4^(2*k+1) * (64*k^2) * (4*k+13) * 7^(4*k+12) < 16^(4*k+12) := by
  by_cases small : k < 5
  · interval_cases k <;> norm_num
  replace small : 5 ≤ k := by omega
  induction k, small using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have step : 4^2 * (64*(k+1)^2) * (4*(k+1)+13) * 7^4 ≤ 64*k^2 * (4*k+13) * 16^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (t^3)]
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, show 4*(k+1)+12 = 4*k+12+4 by omega,
      pow_add 4,pow_add 7,pow_add 16]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right (ih (by omega)) (by norm_num : 0 < 16^4))
    linarith only [Nat.mul_le_mul_left (4^(2*k+1)*7^(4*k+12)) step]

theorem block_decay {k j : ℕ} (hk : 2 ≤ k) (hj : 4*k+12 ≤ j) :
    4^(2*k+1) * (64*k^2) * (j+1) * 7^j < 16^j := by
  induction j, hj using Nat.le_induction with
  | base => exact initial_blocks hk
  | succ j _ ih =>
    rw [pow_succ 7,pow_succ 16]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by norm_num : 0 < 16))
    linarith only [Nat.mul_le_mul_left (4^(2*k+1)*(64*k^2)*7^j)
      (show (j+1+1)*7 ≤ (j+1)*16 by omega)]

theorem cardinality_and_uniqueness_of_blocks {n k j : ℕ} (hk : 2 ≤ k)
    (fit : k+1+64*k^2*j ≤ n)
    (small : 4^(2*k+1)*(n-k)*7^j < 16^j)
    (B : Finset (Cube n 3)) (sep : KSeparated (B : Set (Cube n 3)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = k+(m+1) := ⟨n-k-1,by omega⟩
  rw [Nat.add_sub_cancel_left] at small
  obtain ⟨C⟩ := block_exists hk (le_refl (64*k^2))
  obtain ⟨S,hS,size⟩ := exists_small_tests k
  have le : (S.card:ℝ) ≤ 4^(k+1) := by exact_mod_cast size
  apply cardinality_and_uniqueness_of_residues hk (by omega)
  apply eq_residue_of_contraction hk (by positivity : (0:ℝ) ≤ (7/16)^j)
    (C.contracts j (by omega : 64*k^2*j ≤ m)) hS _ B sep
  have he : (4:ℝ)^(k-1)*4*4^(k+1) = 4^(2*k+1) := by
    rw [←pow_succ,←pow_add]
    congr 1
    omega
  calc
    _ ≤ (4:ℝ)^(k-1)*4*(m+1)*4^(k+1)*(7/16)^j := by gcongr
    _ = ((4:ℝ)^(k-1)*4*4^(k+1))*((m:ℝ)+1)*7^j / 16^j := by rw [div_pow]; ring
    _ < 1 := by rw [he,div_lt_one (by positivity)]; exact_mod_cast small

/-- Unconditional polynomial threshold for all labelled separated families. -/
theorem cubic_cardinality_and_uniqueness {n k : ℕ} (hk : 2 ≤ k)
    (hn : k+1+256*k^2*(k+3) ≤ n)
    (B : Finset (Cube n 3)) (sep : KSeparated (B : Set (Cube n 3)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  let m := n-(k+1)
  let b := 64*k^2
  let j := m/b
  have hb : 0 < b := by unfold b; positivity
  have hj : 4*k+12 ≤ j := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [show (4*k+12)*b = 256*k^2*(k+3) by unfold b; ring]
    unfold m
    omega
  have cover : b*j ≤ m := Nat.mul_div_le _ _
  have above : n-k ≤ b*(j+1) := by
    have := Nat.mod_lt m hb
    have := Nat.mod_add_div m b
    unfold j
    rw [Nat.mul_succ]
    omega
  apply cardinality_and_uniqueness_of_blocks hk (j := j) _ _ B sep
  · change k+1+b*j ≤ n
    unfold m at cover
    omega
  · apply lt_of_le_of_lt _ (block_decay hk hj)
    rw [Nat.mul_assoc (4^(2*k+1)) b]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ above)

end
end WeightedChains.DThree.PathPolynomial
