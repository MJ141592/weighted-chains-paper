import WeightedChains.DThree.SquareElevenFaceRows
import WeightedChains.DThree.FibrePackedProfiles
import WeightedChains.DThree.BitGridReplayCount

/-! Soundness of the packed row tests for all multiplicity profiles of
the 121-cube. -/

namespace WeightedChains.DThree.SquareElevenFace
open FibreTypes Finset
open SquareTenRows (rowSum_eq allIndices_iff multinomial_quad mult4)
open FibrePackedProfiles (profile_total)

set_option maxRecDepth 2048
set_option exponentiation.threshold 2048
attribute [local irreducible] profiles FibreConvolution.base

theorem typeRank_eq (t : Counts) : typeRank t = rankU t := by
  simp [typeRank,rankU,FibreConvolution.rankU,Fin.sum_univ_four]

/-- The integer reciprocals exactly clear the active rank widths. -/
theorem recip_normalized (u : Counts) (hu : u ∈ profiles 11) :
    (recip u : ℝ) * Diagonal.size 11 (typeRank u) = common := by
  rw [typeRank_eq]
  apply BitGridReplay.local_width_normalized
  have := profile_total (n := 11) hu
  unfold rankU FibreConvolution.rankU
  omega

theorem entry_eq (v b c : ℕ) :
    entry v b c = v / base^(122*b+c) % base := by
  simp only [entry,base,FibreConvolution.base,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    ← pow_add,← pow_mul,Nat.mul_add,Nat.mul_assoc,radixBits]

private theorem slice_eq_encode (n a : ℕ) (w : Counts → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (same : ∀ i j l, i+j+l ≤ n → w (quad i j l (n-i-j-l)) = f i j l) :
    FibrePackedProfiles.slice base 122 n a w = encode n a f := by
  rw [FibrePackedProfiles.slice,sum_profiles]
  by_cases h : a ≤ n
  · rw [encode,if_pos h,sum_eq_single_of_mem a (mem_range.mpr (by omega))]
    · simp only [quad,Matrix.cons_val_zero,if_true,rowSum_eq,Nat.shiftLeft_eq_mul_pow,sum_mul]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro l hl
      have hj' := mem_range.mp hj
      have hl' := mem_range.mp hl
      have m := same a j l (by omega)
      simp only [quad] at m
      rw [m]
      change base^(122*j+l) * f a j l = f a j l * 2^(radixBits*l) * 2^(radixBits*122*j)
      simp only [base,FibreConvolution.base,radixBits,← pow_mul,pow_add,Nat.mul_assoc]
      ring
    · intro i _ ne
      simp [quad,ne]
  · rw [encode,if_neg h]
    apply sum_eq_zero
    intro i hi
    have ne : i ≠ a := by have := mem_range.mp hi; omega
    simp [quad,ne]

private theorem checked_product {raw extra : ℕ → ℕ} (ok : ∀ a ≤ 121, checked raw extra a = true)
    (a : ℕ) (ha : a ≤ 121) :
    product raw a = FibrePackedProfiles.multiply base 11 110 a activeWeight (exterior raw) := by
  rw [product,rowSum_eq,FibrePackedProfiles.multiply]
  apply sum_congr rfl
  intro i _
  by_cases le : i ≤ a
  · simp only [le,if_true]
    rw [slice_eq_encode 11 i activeWeight active (fun i j l H ↦ by
      rw [activeWeight,multinomial_quad H]; rfl)]
    have test := ok (a-i) (by omega)
    simp only [checked,Bool.and_eq_true,beq_iff_eq] at test
    exact congrArg (encode 11 i active * ·) (test.1.1.symm.trans
      (slice_eq_encode 110 (a-i) (exterior raw) (fun i b c ↦ entry (raw i) b c)
        (fun _ _ _ _ ↦ rfl)).symm)
  · simp [le]

private theorem carry_bound {raw extra : ℕ → ℕ} (ok : ∀ a ≤ 121, checked raw extra a = true) :
    (∑ u ∈ profiles 11, activeWeight u) * (∑ v ∈ profiles 110, exterior raw v) < base := by
  have active_bound (u : Counts) (hu : u ∈ profiles 11) : activeWeight u ≤ Nat.factorial 11 * common := by
    unfold activeWeight recip
    apply Nat.mul_le_mul _ (Nat.div_le_self ..)
    unfold Nat.multinomial
    rw [(Fin.sum_univ_four u).trans (profile_total (n := 11) hu)]
    exact Nat.div_le_self ..
  have exterior_bound (v : Counts) (hv : v ∈ profiles 110) : exterior raw v ≤ 2^300 := by
    have t := profile_total (n := 110) hv
    have h := ok (v 0) (by omega)
    simp only [checked,Bool.and_eq_true] at h
    have hs := h.1.2
    unfold smallEntries at hs
    have col := (allIndices_iff ..).mp hs (v 1) (by omega)
    exact Nat.le_of_lt (Nat.blt_eq.mp ((allIndices_iff ..).mp col (v 2) (by omega)))
  have U := FibrePackedProfiles.sum_bound activeWeight active_bound
  have V := FibrePackedProfiles.sum_bound (exterior raw) exterior_bound
  have numeric : ((11+1)^4 * (Nat.factorial 11 * common)) * ((110+1)^4 * 2^300) < base := by
    norm_num [base,common,FibreConvolution.base,FibreConvolution.radixBits,
      BitGridReplay.common,Nat.factorial]
  exact (Nat.mul_le_mul U V).trans_lt numeric

/-- All types attain the target incidence. Outside both central phases
the certified inequality is strict. -/
def Scored (z e : Counts → ℕ) : Prop :=
  ∀ t ∈ profiles 121, if rankU t % 34 = 11 ∨ rankU t % 34 = 12 then
    scale * Nat.multinomial univ t ≤ price z t + e t
  else scale * Nat.multinomial univ t < price z t + e t

attribute [local irreducible] activeWeight price exterior product

theorem scored_of_checked {raw extra : ℕ → ℕ} (ok : ∀ a ≤ 121, checked raw extra a = true) :
    Scored (exterior raw) (exterior extra) := by
  intro t ht
  have h := profile_total (n := 121) ht
  have a : t 0 ≤ 121 := by omega
  have h₄ : 121-t 0-t 1-t 2 = t 3 := by omega
  have eq : t = quad (t 0) (t 1) (t 2) (121-t 0-t 1-t 2) := by
    funext i
    fin_cases i <;> simp [quad,h₄]
  have mult := multinomial_quad (n := 121) (a := t 0) (b := t 1) (c := t 2) (by omega)
  rw [← eq] at mult
  have test := ok (t 0) a
  simp only [checked,Bool.and_eq_true] at test
  have hs := test.2
  unfold signs at hs
  have col := (allIndices_iff ..).mp hs (t 1) (by omega)
  have cell := (allIndices_iff ..).mp col (t 2) (by omega)
  let r := (t 1 + 2*t 2 + 3*(121-t 0-t 1-t 2)) % 34
  let target := scale * mult4 121 (t 0) (t 1) (t 2)
  let extraMass := entry (extra (t 0)) (t 1) (t 2)
  change (if r = 11 ∨ r = 12 then
    Nat.ble target (entry (product raw (t 0)) (t 1) (t 2) + extraMass)
    else Nat.blt target (entry (product raw (t 0)) (t 1) (t 2) + extraMass)) = true at cell
  rw [entry_eq,checked_product ok _ a] at cell
  have coeff := FibrePackedProfiles.extract (k := 11) (m := 110) activeWeight (exterior raw)
    (carry_bound ok) t ht
  change _ / base^(122*t 1+t 2) % base = _ at coeff
  have coeff_price := coeff.trans (show _ = price (exterior raw) t by unfold price; rfl)
  rw [coeff_price] at cell
  have rank : r = rankU t % 34 := by simp [r,h₄,rankU,FibreConvolution.rankU]
  have target_eq : target = scale * Nat.multinomial univ t := congrArg (scale * ·) mult.symm
  have extra_eq : extraMass = exterior extra t := by unfold exterior; rfl
  rw [rank,target_eq,extra_eq] at cell
  by_cases inside : rankU t % 34 = 11 ∨ rankU t % 34 = 12
  · rw [if_pos inside]
    exact Nat.ble_eq.mp (by simpa only [inside,if_true] using cell)
  · rw [if_neg inside]
    exact Nat.blt_eq.mp (by simpa only [inside,if_false] using cell)

theorem Scored.cover {z e : Counts → ℕ} (verified : Scored z e) {t : Counts}
    (ht : t ∈ profiles 121) : scale * Nat.multinomial univ t ≤ price z t + e t := by
  have h := verified t ht
  split at h
  · exact h
  · exact h.le

theorem phase_iff (t : Counts) (r : ℕ) (hr : r < 34) :
    (typeRank t : Eventual.Phase 11) = (r : Eventual.Phase 11) ↔ rankU t % 34 = r := by
  rw [typeRank_eq]
  change ((rankU t : ℕ) : ZMod 34) = (r : ZMod 34) ↔ _
  rw [ZMod.natCast_eq_natCast_iff]
  change rankU t % 34 = r % 34 ↔ _
  rw [Nat.mod_eq_of_lt hr]

theorem Scored.outside {z e : Counts → ℕ} (verified : Scored z e) {t : Counts}
    (ht : t ∈ profiles 121) (left : (typeRank t : Eventual.Phase 11) ≠ 11)
    (right : (typeRank t : Eventual.Phase 11) ≠ 12) :
    scale * Nat.multinomial univ t < price z t + e t := by
  have off : ¬(rankU t % 34 = 11 ∨ rankU t % 34 = 12) :=
    fun h ↦ h.elim (fun eq ↦ left ((phase_iff t 11 (by norm_num)).mpr eq))
      (fun eq ↦ right ((phase_iff t 12 (by norm_num)).mpr eq))
  simpa only [off,if_false] using verified t ht

end WeightedChains.DThree.SquareElevenFace
