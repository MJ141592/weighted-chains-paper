import WeightedChains.DThree.TwentyFourSevenRows
import WeightedChains.DThree.FibrePackedProfiles
import WeightedChains.DThree.BitGridReplayRows
import WeightedChains.DThree.TriangleCoupling

/-! The central residue is the unique largest seven-separated family in
the 24-dimensional four-letter cube. -/

namespace WeightedChains.DThree.TwentyFourSeven

open WeightedChains.Cube WeightedChains.DThree.Eventual FibreTypes Finset
open SquareTenRows (rowSum rowSum_eq allIndices allIndices_iff mult4 multinomial_quad)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def rankCount : ℕ → ℤ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | n+1, r => rankCount n r + rankCount n (r-1) + rankCount n (r-2) + rankCount n (r-3)

private theorem size_count (n : ℕ) (r : ℤ) : Diagonal.size n r = rankCount n r := by
  induction n generalizing r with
  | zero => rw [Diagonal.size_zero]; simp [rankCount, apply_ite]
  | succ n ih => simp only [Diagonal.size_step, ih, rankCount, Nat.cast_add]

private def weight (v : Counts) := exterior (v 0) (v 1) (v 2)
private def recip (u : Counts) := localRecip (typeRank u)

private theorem rank_eq (t : Counts) : typeRank t = t 1 + 2*t 2 + 3*t 3 := by
  simp [typeRank, Fin.sum_univ_four]

private theorem clears (u : Counts) (hu : u ∈ profiles 7) :
    (recip u : ℝ) * Diagonal.size 7 (typeRank u) = common := by
  have lookup : allIndices (fun r ↦ localRecip r * rankCount 7 r == common) 22 = true := by rfl
  have total := FibrePackedProfiles.profile_total hu
  have bound : typeRank u < 22 := by rw [rank_eq]; omega
  have h := beq_iff_eq.mp ((allIndices_iff ..).mp lookup _ bound)
  rw [size_count]
  exact_mod_cast h

private theorem eval_score (t : Counts) (ht : t ∈ profiles 24) :
    (∑ u ∈ profiles 7, if u ≤ t then Nat.multinomial univ u * recip u * weight (t-u) else 0) =
      score (t 0) (t 1) (t 2) := by
  have total := FibrePackedProfiles.profile_total ht
  have last : 24-t 0-t 1-t 2 = t 3 := by omega
  rw [sum_profiles, score]
  simp only [rowSum_eq]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro l hl
  have bounds := mem_range.mp hl
  have hj' := mem_range.mp hj
  have hi' := mem_range.mp hi
  let h := 7-i-j-l
  have crit : quad i j l h ≤ t ↔ i ≤ t 0 ∧ j ≤ t 1 ∧ l ≤ t 2 ∧ h ≤ t 3 := by
    constructor
    · intro le
      exact ⟨le 0, le 1, le 2, le 3⟩
    · rintro ⟨a,b,c,d⟩ p
      fin_cases p <;> assumption
  change (if quad i j l h ≤ t then _ else 0) = _
  simp only [crit,last]
  dsimp only [h]
  split_ifs
  · rw [multinomial_quad (n := 7) (a := i) (b := j) (c := l) (by omega)]
    simp only [recip,rank_eq,weight]
    rfl
  · rfl

/-- The entire phase of rank 14 modulo 22 is the unique maximum, with no
support or middle-layer hypothesis on the competing family. -/
theorem unique_maximum (B : Finset (Word 24)) (sep : KSeparated (B : Set (Word 24)) 7) :
    B = family 24 7 14 ∨ B.card < (family 24 7 14).card := by
  let w := wordWeight 24 7 denominator weight
  have hd : 0 < denominator := by norm_num [denominator]
  have hc : 0 < common := by norm_num [common]
  have signs (t : Counts) (ht : t ∈ profiles 24) :
      if (typeRank t : Phase 7) = 14 then typePrice 7 w t ≤ 1 else 1 < typePrice 7 w t := by
    have total := FibrePackedProfiles.profile_total ht
    have last : 24-t 0-t 1-t 2 = t 3 := by omega
    have eq : quad (t 0) (t 1) (t 2) (24-t 0-t 1-t 2) = t := by
      funext i; fin_cases i <;> simp [quad,last]
    have norm := price_normalization (n := 24) (k := 7) (by norm_num) hd hc weight recip clears ht
    rw [eval_score t ht] at norm
    have ok := checked_all (a := t 0) (by omega)
    have second := (allIndices_iff ..).mp ok (t 1) (by omega)
    have sign := (allIndices_iff ..).mp second (t 2) (by omega)
    have mult := multinomial_quad (n := 24) (a := t 0) (b := t 1) (c := t 2) (by omega)
    rw [eq] at mult
    rw [← mult,last, ← rank_eq] at sign
    have cl : ((typeRank t : ℕ) : Phase 7) = 14 ↔ typeRank t % 22 = 14 := by
      change ((typeRank t : ℕ) : Phase 7) = (14 : ℕ) ↔ _
      rw [ZMod.natCast_eq_natCast_iff]
      rfl
    have pos : (0:ℝ) < (Nat.multinomial univ t * denominator * common : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.multinomial_pos ..) hd) hc
    by_cases central : (typeRank t : Phase 7) = 14
    · rw [if_pos central]
      have num := Nat.ble_eq.mp (by simpa only [cl.mp central,if_true] using sign)
      apply (mul_le_mul_iff_left₀ pos).mp
      rw [one_mul]
      change typePrice 7 (wordWeight 24 7 denominator weight) t * _ ≤ _
      rw [norm]
      exact_mod_cast num
    · rw [if_neg central]
      have num := Nat.blt_eq.mp (by simpa only [mt cl.mpr central,if_false] using sign)
      apply (mul_lt_mul_iff_left₀ pos).mp
      rw [one_mul]
      change _ < typePrice 7 (wordWeight 24 7 denominator weight) t * _
      rw [norm]
      exact_mod_cast num
  exact strict_by_type w (wordWeight_nonneg 24 7 denominator weight) 14
    (fun t ht h ↦ by simpa only [h,if_true] using signs t ht)
    (fun t ht h ↦ by simpa only [h,if_false] using signs t ht) B sep

private theorem peak_card : (family 24 7 14).card = 20364331694596 := by
  have phaseTest (s : ℕ) : (s : Phase 7) = 14 ↔ s%22 = 14 := by
    change (s : Phase 7) = (14 : ℕ) ↔ _
    rw [ZMod.natCast_eq_natCast_iff]
    rfl
  rw [TriangleCoupling.card_family_eq_cell_sum, TriangleCoupling.phaseCells, sum_filter]
  simp only [BitGrid.grid, sum_product, BitGrid.weight, phaseTest,
    ← BitGridReplay.chooseFast_eq, ← rowSum_eq]
  rfl

/-- The exact unrestricted maximum, including the attaining family. -/
theorem cardinality_and_uniqueness (B : Finset (Word 24)) (sep : KSeparated (B : Set (Word 24)) 7) :
    B.card ≤ 20364331694596 ∧ (B.card = 20364331694596 ↔ B = family 24 7 14) := by
  rw [← peak_card]
  rcases unique_maximum B sep with eq | lt
  · simp [eq]
  · exact ⟨lt.le, ⟨fun h ↦ (lt.ne h).elim, fun h ↦ congrArg card h⟩⟩

theorem central_separated : KSeparated (family 24 7 14 : Set (Word 24)) 7 := by
  intro x y hx hy le ne
  by_contra! near
  exact ne (phase_inj_on_comparable le near ((mem_family.mp hx).trans (mem_family.mp hy).symm))

end WeightedChains.DThree.TwentyFourSeven
