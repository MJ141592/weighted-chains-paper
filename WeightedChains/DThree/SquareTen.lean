import WeightedChains.DThree.SquareTenCount
import WeightedChains.DThree.SquareTenKernel

/-! The extremal theorem for arbitrary labelled subsets of the 100-square. -/
namespace WeightedChains.DThree.SquareTen

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.FibreTypes
open WeightedChains.DThree.FibreConvolution Finset

set_option maxRecDepth 8192
attribute [local irreducible] profiles

private theorem rank_formula (t : Counts) : typeRank t = rankU t := by
  simp [typeRank,rankU,Fin.sum_univ_four]

theorem of_scored {z : Counts → ℕ} (verified : Scored z) (B : Finset (Word 100))
    (sep : KSeparated (B : Set (Word 100)) 10) :
    B = family 100 10 26 ∨ B.card < (family 100 10 26).card := by
  let recip (u : Counts) := common / localWidth (rankU u)
  have widths (u : Counts) (hu : u ∈ profiles 10) :
      (recip u : ℝ) * Diagonal.size 10 (typeRank u) = common := by
    unfold profiles at hu
    have mass : u 0 + u 1 + u 2 + u 3 = 10 := by
      simpa only [Fin.sum_univ_four] using (mem_filter.mp hu).2
    rw [rank_formula]
    exact local_width_normalized (rankU u) (by unfold rankU; omega)
  have de : 0 < denominator := by norm_num [denominator]
  have co : 0 < common := by norm_num [common]
  have normalized (t : Counts) (ht : t ∈ profiles 100) :
      typePrice 10 (wordWeight 100 10 denominator z) t *
        ((Nat.multinomial univ t * denominator * common : ℕ) : ℝ) =
        (price z t : ℕ) := by
    exact price_normalization (n := 100) (k := 10) (by norm_num) de co z recip widths ht
  have classifier (t : Counts) : (typeRank t : Phase 10) = 26 ↔ rankU t % 31 = 26 := by
    rw [rank_formula]
    change ((rankU t : ℕ) : Phase 10) = ((26 : ℕ) : Phase 10) ↔ _
    rw [ZMod.natCast_eq_natCast_iff]; rfl
  refine strict_by_type (wordWeight 100 10 denominator z) (wordWeight_nonneg 100 10 denominator z) 26 ?_ ?_ B sep
  · intro t ht central
    have yes := (classifier t).mp central
    have score := verified t ht
    rw [if_pos yes] at score
    have pos : 0 < Nat.multinomial univ t * denominator * common :=
      Nat.mul_pos (Nat.mul_pos (Nat.multinomial_pos ..) de) co
    have cast : (0:ℝ) < (Nat.multinomial univ t * denominator * common : ℕ) := by exact_mod_cast pos
    have h := normalized t ht
    have bd : (price z t : ℝ) ≤ (Nat.multinomial univ t * denominator * common : ℕ) := by
      exact_mod_cast score
    rw [← h] at bd
    exact (mul_le_mul_iff_left₀ cast).mp (by simpa only [one_mul] using bd)
  · intro t ht ext
    have no := fun h ↦ ext ((classifier t).mpr h)
    have score := verified t ht
    rw [if_neg no] at score
    have pos : 0 < Nat.multinomial univ t * denominator * common :=
      Nat.mul_pos (Nat.mul_pos (Nat.multinomial_pos ..) de) co
    have cast : (0:ℝ) < (Nat.multinomial univ t * denominator * common : ℕ) := by exact_mod_cast pos
    have h := normalized t ht
    have bd : ((Nat.multinomial univ t * denominator * common : ℕ) : ℝ) < price z t := by exact_mod_cast score
    rw [← h] at bd
    exact (mul_lt_mul_iff_left₀ cast).mp (by simpa only [one_mul] using bd)

/-- Rank 26 modulo 31 attains the bound. -/
theorem central_separated : KSeparated (family 100 10 26 : Set (Word 100)) 10 := by
  intro x y hx hy le ne
  by_contra! near
  exact ne (phase_inj_on_comparable le near ((mem_family.mp hx).trans (mem_family.mp hy).symm))

/-- The exact unrestricted maximum at the tenth square and its only
equality case. Both the certificate and the integer count reduce in Lean. -/
theorem cardinality_and_uniqueness (B : Finset (Word 100))
    (sep : KSeparated (B : Set (Word 100)) 10) :
    B.card ≤ 59674581538814447048803727709832394526452423406637343269544 ∧
    (B.card = 59674581538814447048803727709832394526452423406637343269544 ↔
      B = family 100 10 26) := by
  obtain ⟨z,cert⟩ := exists_scored
  rw [← card_central]
  rcases of_scored cert B sep with eq | smaller
  · simp [eq]
  · exact ⟨smaller.le,⟨fun he ↦ (smaller.ne he).elim,fun he ↦ congrArg card he⟩⟩

end WeightedChains.DThree.SquareTen
