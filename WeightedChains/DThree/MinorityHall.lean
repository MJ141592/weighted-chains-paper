import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Card

/-!
# Weighted Hall inequalities from minority cuts

The two sides of a finite bipartite graph contain copies of one finite box.
Each box index gives an edge between its two copies. If a source cut occupies
more than half the box, the targets outside its neighborhood occupy less than
half. Equal total weights then turn the Hall bound for those targets into the
bound for the original cut. This is the finite cut argument used for both
fixed and variable gaps between two rank residues.
-/

namespace WeightedChains.DThree.MinorityHall

open Finset

variable {ι α β : Type*}

/-- Targets adjacent to at least one member of the source cut. -/
noncomputable def neighbors [Fintype β] (E : α → β → Prop) (S : Finset α) : Finset β := by
  classical
  exact univ.filter fun y ↦ ∃ x ∈ S, E x y

@[simp] theorem mem_neighbors [Fintype β] {E : α → β → Prop} {S : Finset α} {y : β} :
    y ∈ neighbors E S ↔ ∃ x ∈ S, E x y := by
  classical
  simp [neighbors]

/-- The cut contains at most half the indices of the embedded box. -/
def IsMinority [Fintype ι] (box : ι ↪ α) (S : Finset α) : Prop :=
  2 * (S.preimage box box.injective.injOn).card ≤ Fintype.card ι

variable [Fintype ι] [Fintype β]
variable {E : α → β → Prop} {left : ι ↪ α} {right : ι ↪ β}
variable {μ : α → ℕ} {ν : β → ℕ}

private theorem uncovered_box_lt_half [DecidableEq β] (sameIndex : ∀ i, E (left i) (right i))
    {S : Finset α} (large : ¬ IsMinority left S) :
    2 * ((neighbors E S)ᶜ.preimage right right.injective.injOn).card < Fintype.card ι := by
  classical
  let A := S.preimage left left.injective.injOn
  let U := (neighbors E S)ᶜ.preimage right right.injective.injOn
  have disjointIndices : U ⊆ Aᶜ := by
    intro i hi
    refine mem_compl.mpr fun hs ↦ ?_
    exact (mem_compl.mp (mem_preimage.mp hi))
      (mem_neighbors.mpr ⟨left i, mem_preimage.mp hs, sameIndex i⟩)
  have bound := card_le_card disjointIndices
  have total := A.card_compl_add_card
  change ¬ 2 * A.card ≤ Fintype.card ι at large
  change 2 * U.card < Fintype.card ι
  omega

variable [Fintype α]

private theorem reverse_neighbors_subset [DecidableEq α] [DecidableEq β] (S : Finset α) :
    neighbors (Function.swap E) (neighbors E S)ᶜ ⊆ Sᶜ := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_neighbors.mp hx
  exact mem_compl.mpr fun hs ↦ (mem_compl.mp hy) (mem_neighbors.mpr ⟨x, hs, hxy⟩)

private theorem balanced_complements [DecidableEq α] [DecidableEq β]
    (balance : ∑ x, μ x = ∑ y, ν y) (S : Finset α) (T : Finset β) :
    S.sum μ + Sᶜ.sum μ = T.sum ν + Tᶜ.sum ν :=
  (S.sum_add_sum_compl μ).trans (balance.trans (T.sum_add_sum_compl ν).symm)

/-- Weighted Hall for minority cuts on both sides implies weighted Hall for
every source cut, including the whole side. The roles of the sides can be
interchanged. -/
theorem hall_of_minority (sameIndex : ∀ i, E (left i) (right i))
    (balance : ∑ x, μ x = ∑ y, ν y)
    (source : ∀ S, IsMinority left S → S.sum μ ≤ (neighbors E S).sum ν)
    (target : ∀ U, IsMinority right U → U.sum ν ≤ (neighbors (Function.swap E) U).sum μ)
    (S : Finset α) : S.sum μ ≤ (neighbors E S).sum ν := by
  classical
  by_cases small : IsMinority left S
  · exact source S small
  have dual : (neighbors E S)ᶜ.sum ν ≤ Sᶜ.sum μ :=
    (target _ (uncovered_box_lt_half sameIndex small).le).trans
      (sum_le_sum_of_subset (reverse_neighbors_subset S))
  have split := balanced_complements balance S (neighbors E S)
  omega

/-- Positive source weights and strict bounds on nonempty proper minority
cuts give strict weighted Hall on every nonempty proper source cut. -/
theorem strict_hall_of_minority (sameIndex : ∀ i, E (left i) (right i))
    (balance : ∑ x, μ x = ∑ y, ν y) (positive : ∀ x, 0 < μ x)
    (source : ∀ S, IsMinority left S → S.Nonempty → S ≠ univ → S.sum μ < (neighbors E S).sum ν)
    (target : ∀ U, IsMinority right U → U.Nonempty → U ≠ univ →
      U.sum ν < (neighbors (Function.swap E) U).sum μ)
    {S : Finset α} (occupied : S.Nonempty) (proper : S ≠ univ) :
    S.sum μ < (neighbors E S).sum ν := by
  classical
  by_cases small : IsMinority left S
  · exact source S small occupied proper
  have minority := uncovered_box_lt_half sameIndex small
  have dual : (neighbors E S)ᶜ.sum ν < Sᶜ.sum μ := by
    rcases (neighbors E S)ᶜ.eq_empty_or_nonempty with empty | nonempty
    · rw [empty, sum_empty]
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (proper ∘ (compl_eq_empty_iff S).mp)
      exact sum_pos_iff.mpr ⟨x, hx, positive x⟩
    · have properTarget : (neighbors E S)ᶜ ≠ univ := by
        intro full
        rw [full, preimage_univ, card_univ] at minority
        omega
      exact (target _ minority.le nonempty properTarget).trans_le
        (sum_le_sum_of_subset (reverse_neighbors_subset S))
  have split := balanced_complements balance S (neighbors E S)
  omega

end WeightedChains.DThree.MinorityHall
