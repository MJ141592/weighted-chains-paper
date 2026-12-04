import WeightedChains.DThree.SquareTenRows
import WeightedChains.DThree.FibreConvolution

/-! Soundness of the row checks for the tenth critical square. -/
namespace WeightedChains.DThree.SquareTenReplay
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048
set_option maxHeartbeats 90000
set_option Elab.async false
open WeightedChains.DThree.FibreTypes WeightedChains.DThree.FibreConvolution
  WeightedChains.DThree.SquareTenRows Finset

private theorem total {n : ℕ} {t : Counts} (ht : t ∈ profiles n) :
    t 0 + t 1 + t 2 + t 3 = n :=
  (Fin.sum_univ_four t).symm.trans (mem_filter.mp ht).2

private theorem profiles_card (n : ℕ) : (profiles n).card ≤ (n+1)^4 := by
  unfold profiles
  refine (card_filter_le ..).trans_eq ?_
  simp [Fintype.card_piFinset]

attribute [local irreducible] profiles base allIndices checked
  product exterior smallEntries signs activeWeight

private theorem bound_sum {n C : ℕ} (f : Counts → ℕ) (h : ∀ t ∈ profiles n, f t ≤ C) :
    ∑ t ∈ profiles n, f t ≤ (n+1)^4 * C := by
  calc
    _ ≤ ∑ _t ∈ profiles n, C := sum_le_sum h
    _ = (profiles n).card * C := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (profiles_card n)

private theorem carry_bound {raw : ℕ → ℕ} (ok : ∀ a ≤ 100, checked raw a = true) :
    (∑ u ∈ profiles 10, activeWeight u) * (∑ v ∈ profiles 90, exterior raw v) < base := by
  have active_bound (u : Counts) (hu : u ∈ profiles 10) : activeWeight u ≤ (Nat.factorial 10) * common := by
    unfold activeWeight
    apply Nat.mul_le_mul _ (Nat.div_le_self ..)
    unfold Nat.multinomial
    rw [(Fin.sum_univ_four u).trans (total (n:=10) hu)]
    exact Nat.div_le_self ..
  have exterior_bound (v : Counts) (hv : v ∈ profiles 90) : exterior raw v ≤ 2^262 := by
    have t := total (n:=90) hv
    have h := ok (v 0) (by omega)
    simp only [checked,Bool.and_eq_true] at h
    have hs := h.1.2
    unfold smallEntries at hs
    have h₁ := (allIndices_iff ..).mp hs (v 1) (by omega)
    unfold exterior
    exact Nat.le_of_lt (Nat.blt_eq.mp ((allIndices_iff ..).mp h₁ (v 2) (by omega)))
  have U := bound_sum (n:=10) (C:=(Nat.factorial 10)*common) activeWeight active_bound
  have V := bound_sum (n:=90) (C:=2^262) (exterior raw) exterior_bound
  have numeric : ((10+1)^4 * (Nat.factorial 10 * common)) * ((90+1)^4 * 2^262) < base := by
    norm_num [base,radixBits,common,Nat.factorial]
  exact (Nat.mul_le_mul U V).trans_lt numeric

theorem scored_of_checked {raw : ℕ → ℕ} (ok : ∀ a ≤ 100, checked raw a = true) :
    Scored (exterior raw) := by
  intro t ht
  have h := total (n:=100) ht
  have a : t 0 ≤ 100 := by omega
  have h₄ : 100-t 0-t 1-t 2=t 3 := by omega
  have eq : t = quad (t 0) (t 1) (t 2) (100-t 0-t 1-t 2) := by
    funext i
    fin_cases i <;> simp [quad,h₄]
  have mult := multinomial_quad (n := 100) (a := t 0) (b := t 1) (c := t 2) (by omega)
  rw [← eq] at mult
  have test := ok (t 0) a
  simp only [checked,Bool.and_eq_true] at test
  have hs := test.2
  unfold signs at hs
  have col := (allIndices_iff ..).mp hs (t 1) (by omega)
  have cell := (allIndices_iff ..).mp col (t 2) (by omega)
  change (if (t 1+2*t 2+3*(100-t 0-t 1-t 2))%31=26 then
    Nat.ble (entry (product raw (t 0)) (t 1) (t 2)) (mult4 100 (t 0) (t 1) (t 2)*denominator*common)
    else Nat.blt (mult4 100 (t 0) (t 1) (t 2)*denominator*common)
      (entry (product raw (t 0)) (t 1) (t 2))) = true at cell
  rw [entry_eq,checked_product ok _ a] at cell
  change (if _ then Nat.ble (multiply (t 0) (exterior raw)/base^address t % base) _
    else Nat.blt _ (multiply (t 0) (exterior raw)/base^address t % base)) = true at cell
  rw [extract_price _ (carry_bound ok) t ht,← mult,h₄] at cell
  change (if rankU t % 31 = 26 then _ else _) = true at cell
  by_cases inside : rankU t % 31 = 26
  · rw [if_pos inside]
    exact Nat.ble_eq.mp (by simpa only [inside,if_true] using cell)
  · rw [if_neg inside]
    exact Nat.blt_eq.mp (by simpa only [inside,if_false] using cell)

end WeightedChains.DThree.SquareTenReplay
