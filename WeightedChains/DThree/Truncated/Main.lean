import WeightedChains.DThree.Truncated.Cells

/-! The optimal cardinality of separated families in the four-letter cube
truncated at any rank R ≤ min(floor(3n/2), n+k+1). -/

namespace WeightedChains.DThree.Truncated
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.SupportBands Finset
noncomputable section

theorem cap_profile (k l s t : ℕ) :
    (∑ u : Word l, ∑ v : Cube s 1,
      pathPoly k * mon (Fin.append u (Fin.append (middleWord v) (paired t)))) =
      letters^l * middle^s * pair^t * pathPoly k := by
  simp only [mon_append,paired_mon]
  simp_rw [← mul_sum,← sum_mul,middle_words,all_words]
  ring

/-- The full cardinality bound holds in this entire rank truncation. -/
theorem cardinality {n k R : ℕ} (hk : 0 < k) (middleBound : 2*R ≤ 3*n) (cut : R ≤ n+k+1)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) (cap : ∀ x ∈ B, rank x ≤ R) :
    B.card ≤ (truncated n 3 k R).card := by
  let A := truncated n 3 k R
  let P (u : Poly) := score B u ≤ score A u
  have all : P (letters^n) := by
    apply CappedTails.capped_induction (X 0) (X 1) (X 2) (X 3) hk P
    · intro u v hu hv
      change score B (u+v) ≤ score A (u+v)
      rw [map_add,map_add]
      exact Nat.add_le_add hu hv
    · intro l s t dim
      obtain rfl : n = k+(l+(s+(t+t))) := by omega
      change score B (letters^l*middle^s*pair^t*pathPoly k) ≤
        score A (letters^l*middle^s*pair^t*pathPoly k)
      rw [← cap_profile]
      simp only [map_sum]
      exact sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ full_cell B sep cap _
    · intro s t j dim width started
      obtain rfl : n = j+(s+(t+t)) := by omega
      exact short_cell B sep cap width started cut middleBound
  change score B (letters^n) ≤ score A (letters^n) at all
  rw [← all_words,map_sum,map_sum] at all
  simp only [score_mon,Diagonal.sum_orbit] at all
  exact Nat.le_of_mul_le_mul_left all Fintype.card_pos

/-- The claimed bound is attained by the residue with top rank R. -/
theorem extremal {n k R : ℕ} (hk : 0 < k) (mid : 2*R ≤ 3*n) (cut : R ≤ n+k+1) :
    KSeparated (truncated n 3 k R : Set (Word n)) k ∧
      ∀ B : Finset (Word n), KSeparated (B : Set (Word n)) k →
        (∀ x ∈ B, rank x ≤ R) → B.card ≤ (truncated n 3 k R).card := by
  refine ⟨?_,fun B sep cap ↦ cardinality hk mid cut B sep cap⟩
  intro x y hx hy le ne
  have ex := (mem_filter.mp hx).2.2
  have ey := (mem_filter.mp hy).2.2
  have same : phase k x = phase k y := (ZMod.natCast_eq_natCast_iff ..).mpr (by
    simpa only [Nat.mul_comm k 3] using ex.trans ey.symm)
  by_contra! close
  exact ne (phase_inj_on_comparable le close same)

end
end WeightedChains.DThree.Truncated
