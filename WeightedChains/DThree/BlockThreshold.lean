import WeightedChains.DThree.PhaseBlocks

/-! A finite path weighting gives a uniform threshold in all larger dimensions. -/

namespace WeightedChains.DThree.PhaseBlocks
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section

/-- A cover of optimal cost may use short cliques. Positive mass on every
full test suffices to identify all extremizers. -/
theorem optimal_clique_cover {n k : ℕ} (hk : 2 ≤ k) (hn : k < n)
    (p : Finset (Word n) → ℝ) (pos : ∀ T, 0 ≤ p T)
    (cliques : ∀ T, 0 < p T → ∀ x ∈ T, ∀ y ∈ T,
      (x ≤ y ∨ y ≤ x) ∧ hammingDistance x y ≤ k)
    (full : ∀ T, Test k T → 0 < p T)
    (covers : ∀ x, 1 ≤ ∑ T : Finset (Word n), if x ∈ T then p T else 0)
    (cost : ∑ T, p T = ((lowerResidueFinset n 3 k).card : ℝ))
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  classical
  apply cardinality_and_uniqueness_of_residues hk (by omega) B
  intro best
  apply Hits.eq_global_family hk hn
  have meet (T) (h : 0 < p T) : (T.filter (· ∈ B)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,xb⟩ := mem_filter.mp hx
    obtain ⟨yt,yb⟩ := mem_filter.mp hy
    obtain ⟨xy | yx, dist⟩ := cliques T h x xt y yt
    · by_contra ne
      exact dist.not_gt (sep xb yb xy ne)
    · by_contra ne
      rw [hammingDistance_comm] at dist
      exact dist.not_gt (sep yb xb yx (Ne.symm ne))
  obtain ⟨upper,tight⟩ := incidence_bound p pos B meet
  have capacity : ((lowerResidueFinset n 3 k).card : ℝ) ≤ B.card := by
    have h := best (lowerMiddleRank n 3 : ℕ)
    rw [family_lower] at h
    exact_mod_cast h
  have lower := sum_le_sum (s := B) (fun x _ ↦ covers x)
  simp only [sum_const,nsmul_one] at lower
  intro T hT
  exact tight (le_antisymm upper (cost ▸ capacity.trans lower)) T (full T hT)

/-- Turn nonnegative full-path masses and pointwise coverage bounds into a block. -/
def blockOfPaths {k b : ℕ} {q : ℝ} (p : Finset (Word b) → ℝ)
    (hp : ∀ T, 0 ≤ p T) (ht : ∀ T, 0 < p T → Test k T)
    (bounds : ∀ x,
      let w := ∑ T : Finset (Word b), if x ∈ T then p T else 0
      1 - q ≤ w ∧ w ≤ 1) : FractionalBlock k b q where
  coverage x := ∑ T : Finset (Word b), if x ∈ T then p T else 0
  lower x := (bounds x).1
  upper x := (bounds x).2
  dual g hg := by
    classical
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_nonpos
    intro T _
    have e : (∑ x : Word b, (if x ∈ T then p T else 0) * g x) = p T * ∑ x ∈ T, g x := by
      rw [mul_sum]
      simp_rw [ite_mul,zero_mul]
      simp
    rw [e]
    rcases (hp T).eq_or_lt with h | h
    · simp [← h]
    · exact mul_nonpos_of_nonneg_of_nonpos h.le (hg T (ht T h))

private theorem geometric {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hh : q ≤ 1/2)
    {s₀ : ℕ} (base : a * (s₀+1) * q^s₀ < 1) {s : ℕ} (hs : s₀ ≤ s) :
    a * (s+1) * q^s < 1 := by
  induction s, hs using Nat.le_induction with
  | base => exact base
  | succ s _ ih =>
    have step : ((s:ℝ)+1+1)*q ≤ s+1 := by
      calc
        _ ≤ ((s:ℝ)+1+1)*(1/2) := by gcongr
        _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) s]
    rw [Nat.cast_succ,pow_succ]
    calc
      _ = a * (((s:ℝ)+1+1)*q) * q^s := by ring
      _ ≤ a * (s+1) * q^s := by gcongr
      _ < 1 := ih

/-- Check one scalar inequality at the starting number of disjoint blocks. -/
theorem eventual_of_block {k b s₀ n : ℕ} {q : ℝ} (hk : 2 ≤ k) (hb : 0 < b)
    (C : FractionalBlock k b q) (hq : q ≤ 1/2)
    (base : (4:ℝ)^(2*k+1) * b * (s₀+1) * q^s₀ < 1)
    (hn : k+1+b*s₀ ≤ n) (B : Finset (Word n)) (hB : KSeparated (B : Set (Word n)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = k+(m+1) := ⟨n-(k+1),by omega⟩
  let s := m/b
  have hs : s₀ ≤ s := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.mul_comm]; omega)
  have hn' := Nat.lt_mul_div_succ m hb
  have hu : (m:ℝ)+1 ≤ (b:ℝ)*(s+1) := by
    exact_mod_cast (show m+1 ≤ b*(s+1) by dsimp [s]; omega)
  have hq₀ : 0 ≤ q := by linarith [C.lower 0,C.upper 0]
  obtain ⟨S,hS,hsize⟩ := exists_small_tests k
  have hsize' : (S.card : ℝ) ≤ (4:ℝ)^(k+1) := by exact_mod_cast hsize
  apply cardinality_and_uniqueness_of_residues hk (by omega) B
  apply eq_residue_of_contraction hk (pow_nonneg hq₀ s)
    (C.contracts s (by dsimp [s]; exact Nat.mul_div_le m b)) hS _ B hB
  calc
    _ ≤ (4:ℝ)^(k-1)*4*(b*(s+1))*(4:ℝ)^(k+1)*q^s := by gcongr
    _ = (4:ℝ)^(2*k+1)*b*(s+1)*q^s := by
      obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show 2*(j+1)+1 = j+(j+1+1)+1 by omega,pow_succ,pow_add]
      ring
    _ < 1 := geometric (by positivity) hq₀ hq base hs

/-- The verified dimension-68 weighting at separation four needs two blocks. -/
theorem four_of_block (C : FractionalBlock 4 68 (1/7350:ℝ)) {n : ℕ} (hn : 141 ≤ n)
    (B : Finset (Word n)) (hB : KSeparated (B : Set (Word n)) 4) :
    B.card ≤ (lowerResidueFinset n 3 4).card ∧
      (B.card = (lowerResidueFinset n 3 4).card ↔
        B = lowerResidueFinset n 3 4 ∨ B = upperResidueFinset n 3 4) := by
  exact eventual_of_block (s₀ := 2) (by norm_num) (by norm_num) C (by norm_num)
    (by norm_num) hn B hB

end
end WeightedChains.DThree.PhaseBlocks
