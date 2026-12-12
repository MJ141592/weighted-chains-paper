import WeightedChains.DThree.RealTransport
import WeightedChains.DThree.BandMeasure

/-!
# Simultaneous reservation of reset paths

An exceptional edge has a unique reserved path. Its flow is the price
of that entire path. Other reserved paths can have a prescribed price,
for example to pay for sites outside the band. The ordinary edge floors
are computed with the caps, before the real transport is chosen.
-/
namespace WeightedChains.DThree.BandTransport
open WeightedChains.Cube Eventual Finset RealTransport
open TriangleCoupling (WordConflict)
noncomputable section
variable {n k D : ℕ} {α τ : Type} [Fintype α] [Fintype τ]

abbrev MatrixFlow (α : Type) := ℕ → α → α → ℝ

/-- Indices in α can be digit types. Each reserved path has an index in
each layer and a simultaneous labelled realization. The optional pivot
specifies the unique edge that sets the price. -/
structure Schedule (n k D : ℕ) (α τ : Type) where
  label : ℕ → α → Word n
  cap : MatrixFlow α
  route : τ → ℕ → α
  path : τ → ℕ → Word n
  pivot : τ → Option (ℕ × α × α)
  fixed : τ → ℝ
  fixed_nn : ∀ t, 0 ≤ fixed t
  cap_nn : ∀ j < D, 0 ≤ cap j
  timed : ∀ t j a b, pivot t = some (j,a,b) → j < D
  unique : ∀ t j a b, pivot t = some (j,a,b) →
    ∀ s, (route s j = a ∧ route s (j+1) = b) ↔ s = t
  same : ∀ t j, j ≤ D → typeOf (path t j) = typeOf (label j (route t j))
  clique : ∀ t i j, i < j → j ≤ D → WordConflict k (path t i) (path t j)
  ordinary : ∀ j < D, ∀ a b, 0 < cap j a b → (¬ ∃ t, pivot t = some (j,a,b)) →
    ∃ u v : Word n, u ≤ v ∧ rank v = rank u + 1 ∧
      typeOf u = typeOf (label j a) ∧ typeOf v = typeOf (label (j+1) b)

namespace Schedule
variable (Z : Schedule n k D α τ)

def price (F : MatrixFlow α) (t : τ) :=
  match Z.pivot t with
  | none => Z.fixed t
  | some (j,a,b) => F j a b

def reserved (F : MatrixFlow α) (j : ℕ) (a b : α) : ℝ := by
  classical
  exact ∑ t, if Z.route t j = a ∧ Z.route t (j+1) = b then Z.price F t else 0

def floor (j : ℕ) (a b : α) : ℝ := by
  classical
  exact if ∃ t, Z.pivot t = some (j,a,b) then 0 else Z.reserved Z.cap j a b

omit [Fintype α] [Fintype τ] in
theorem price_nn {F : MatrixFlow α} (nn : ∀ j < D, 0 ≤ F j) (t : τ) : 0 ≤ Z.price F t := by
  unfold price
  split
  · exact Z.fixed_nn _
  · exact nn _ (Z.timed _ _ _ _ ‹_›) _ _

omit [Fintype α] in
theorem reserved_nn {F : MatrixFlow α} (nn : ∀ j < D, 0 ≤ F j) (j) : 0 ≤ Z.reserved F j := by
  intro a b
  apply sum_nonneg
  intro t _
  split
  · exact Z.price_nn nn _
  · exact le_rfl

omit [Fintype α] in
theorem floor_nn (j) : 0 ≤ Z.floor j := by
  intro a b
  unfold floor
  split
  · exact le_rfl
  · exact Z.reserved_nn Z.cap_nn j a b

omit [Fintype α] in
/-- At a reset the entire chosen edge flow is consumed, even when its
cap was larger. Ordinary incidences consume at most their floor. -/
theorem residual_properties {F : MatrixFlow α} (feasible : ∀ j < D, F j ∈ Set.Icc (Z.floor j) (Z.cap j))
    (j) (hj : j < D) (a b : α) :
    0 ≤ F j a b - Z.reserved F j a b ∧
      (0 < F j a b - Z.reserved F j a b → 0 < Z.cap j a b ∧ ¬∃ t, Z.pivot t = some (j,a,b)) := by
  classical
  have nn : ∀ i < D, 0 ≤ F i := fun i hi ↦ (Z.floor_nn i).trans (feasible i hi).1
  by_cases h : ∃ t, Z.pivot t = some (j,a,b)
  · obtain ⟨t,e⟩ := h
    have eq : Z.reserved F j a b = F j a b := by
      simp [reserved,Z.unique _ _ _ _ e,price,e]
    simp [eq]
  have le : Z.reserved F j a b ≤ Z.reserved Z.cap j a b := by
    apply sum_le_sum
    intro t _
    split
    · unfold price
      split
      · exact le_rfl
      · exact (feasible _ (Z.timed _ _ _ _ ‹_›)).2 _ _
    · exact le_rfl
  have paid := (feasible j hj).1 a b
  rw [floor,if_neg h] at paid
  refine ⟨sub_nonneg.mpr (le.trans paid),fun pos ↦ ⟨?_,h⟩⟩
  exact ((Z.reserved_nn nn j a b).trans_lt (sub_pos.mp pos)).trans_le ((feasible j hj).2 a b)

theorem reserved_sum (F : MatrixFlow α) (j) (f : α → α → ℝ) :
    ∑ a, ∑ b, Z.reserved F j a b * f a b =
      ∑ t, Z.price F t * f (Z.route t j) (Z.route t (j+1)) := by
  classical
  simp only [reserved,sum_mul,ite_mul,zero_mul,ite_and]
  simp_rw [sum_comm (s := (univ : Finset α)) (t := (univ : Finset τ))]
  simp

variable [DecidableEq α]

/-- The residual cut inequalities after reserving the common floors. -/
structure CutsFor (μ : ℕ → α → ℝ) : Prop where
  ordered : ∀ j < D, Z.floor j ≤ Z.cap j
  balance : ∀ j < D, ∑ a, μ j a = ∑ b, μ (j+1) b
  cuts : ∀ j < D, Cuts (μ j - row (Z.floor j)) (μ (j+1) - col (Z.floor j)) (Z.cap j - Z.floor j)

theorem solve {μ : ℕ → α → ℝ} (h : Z.CutsFor μ) :
    ∃ F : MatrixFlow α, ∀ j < D,
      F j ∈ Set.Icc (Z.floor j) (Z.cap j) ∧ row (F j) = μ j ∧ col (F j) = μ (j+1) := by
  have each (j) : ∃ f, j < D →
      f ∈ Set.Icc (Z.floor j) (Z.cap j) ∧ row f = μ j ∧ col f = μ (j+1) := by
    by_cases hj : j < D
    · obtain ⟨f,hf⟩ := transport_with_floors (h.ordered _ hj) (h.balance _ hj) (h.cuts _ hj)
      exact ⟨f,fun _ ↦ hf⟩
    exact ⟨0,fun a ↦ (hj a).elim⟩
  choose F hF using each
  exact ⟨F,hF⟩

end Schedule
end
end WeightedChains.DThree.BandTransport
