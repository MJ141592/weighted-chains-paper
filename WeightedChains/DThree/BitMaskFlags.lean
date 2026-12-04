import Mathlib

/-!
# Simultaneous relabelling of nested subsets

Two flags with the same sizes have equally large corresponding parts: the
inner set, the difference of the two sets, and the complement of the outer set.
-/

namespace WeightedChains.DThree.BitMask

open Finset

variable {α : Type*} [DecidableEq α]

private def region (a b : Finset α) (i : α) : Fin 3 :=
  if i ∈ a then 0 else if i ∈ b then 1 else 2

private theorem region_zero (a b : Finset α) (i : α) : region a b i = 0 ↔ i ∈ a := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [region, ha, hb]

private theorem region_two {a b : Finset α} (ab : a ⊆ b) (i : α) :
    region a b i = 2 ↔ i ∉ b := by
  by_cases ha : i ∈ a
  · simp [region, ha, ab ha]
  · by_cases hb : i ∈ b <;> simp [region, ha, hb]

variable [Fintype α]

private theorem region_counts {a b : Finset α} (ab : a ⊆ b) (j : Fin 3) :
    Fintype.card {i // region a b i = j} =
      (![a.card, b.card - a.card, Fintype.card α - b.card] : Fin 3 → ℕ) j := by
  rw [Fintype.card_subtype]
  fin_cases j
  · simp [region_zero]
  · have middle : univ.filter (fun i ↦ region a b i = 1) = b \ a := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [region, ha, hb]
    simpa [middle] using card_sdiff_of_subset ab
  · have outside : univ.filter (fun i ↦ region a b i = 2) = bᶜ := by
      ext i
      simp [region_two ab]
    simp [outside, card_compl]

/-- A common permutation carries both levels of one flag to the corresponding
levels of another. The two levels may coincide or be empty. -/
theorem exists_perm_flags {a b a' b' : Finset α} (ab : a ⊆ b) (ab' : a' ⊆ b')
    (ha : a.card = a'.card) (hb : b.card = b'.card) :
    ∃ e : Equiv.Perm α, ∀ i, (i ∈ a ↔ e i ∈ a') ∧ (i ∈ b ↔ e i ∈ b') := by
  let f (j : Fin 3) : {i // region a b i = j} ≃ {i // region a' b' i = j} :=
    Fintype.equivOfCardEq (by rw [region_counts ab, region_counts ab', ha, hb])
  refine ⟨Equiv.ofFiberEquiv f, fun i ↦ ?_⟩
  have eq := Equiv.ofFiberEquiv_map f i
  constructor
  · rw [← region_zero a b i, ← region_zero a' b' _, eq]
  · rw [← not_iff_not, ← region_two ab i, ← region_two ab' _, eq]

end WeightedChains.DThree.BitMask
