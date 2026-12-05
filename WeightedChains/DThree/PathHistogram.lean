import WeightedChains.DThree.Diagonal.OrbitAverage
import WeightedChains.DThree.PathCounts

/-! The joint digit histogram of two comparable words gives the increasing
edge multiplicities. Its row and column sums identify the number of paths. -/

namespace WeightedChains.DThree.PathRealization

open WeightedChains.Cube Diagonal Finset PathCounts

variable {n : ℕ}

/-- Number of coordinates with a prescribed lower and upper digit. -/
def joint (x y : Word n) (a b : Fin 4) : ℕ :=
  (univ.filter fun i ↦ x i = a ∧ y i = b).card

theorem joint_of_gt {x y : Word n} (le : x ≤ y) {a b : Fin 4} (h : b < a) :
    joint x y a b = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro i _ ⟨rfl, rfl⟩
  exact (not_le_of_gt h) (le i)

private theorem row (x y : Word n) (a : Fin 4) :
    typeOf x a = ∑ b, joint x y a b := by
  symm
  simpa [typeOf, joint, filter_filter] using
    sum_card_fiberwise_eq_card_filter (univ.filter fun i ↦ x i = a) univ y

private theorem column (x y : Word n) (b : Fin 4) :
    typeOf y b = ∑ a, joint x y a b := by
  symm
  simpa [typeOf, joint, filter_filter, and_comm] using
    sum_card_fiberwise_eq_card_filter (univ.filter fun i ↦ y i = b) univ x

/-- The six possible labels of a changing coordinate. -/
def edges (x y : Word n) : Edges :=
  ⟨joint x y 0 1, joint x y 0 2, joint x y 0 3,
   joint x y 1 2, joint x y 1 3, joint x y 2 3⟩

/-- A path is indexed by its shape and its copy number. -/
abbrev Paths (x y : Word n) := Σ k : Kind, Fin (count (edges x y) k)

/-- Stationary slots are indexed by their digit and its copy number. -/
abbrev Fixed (x y : Word n) := Σ a : Fin 4, Fin (joint x y a a)

/-- The path count is the sum of the positive differences of digit counts. -/
theorem card_paths {x y : Word n} (le : x ≤ y) :
    Fintype.card (Paths x y) = ∑ a, (typeOf x a - typeOf y a) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [total, Fin.sum_univ_four (fun a : Fin 4 ↦ typeOf x a - typeOf y a)]
  dsimp only [edges]
  simp_rw [row x y, column x y]
  simp (disch := omega) only [Fin.sum_univ_four, joint_of_gt le]
  omega

end WeightedChains.DThree.PathRealization
