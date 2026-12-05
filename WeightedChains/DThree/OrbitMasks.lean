import WeightedChains.DThree.OrbitConcentration
import Mathlib.Algebra.Group.Action.Basic

/-! Apply the two-round estimate to products of involutions indexed by masks. -/

namespace WeightedChains.DThree.OrbitMasks

open WeightedChains.Cube Finset

variable {P G : Type*} [Fintype P] [Group G] [Fintype G] [DecidableEq G]

/-- The number of transpositions omitted from a mask, including dummy sites. -/
def missing (u : P → Bool) : ℕ := (univ.filter fun p ↦ u p = false).card

noncomputable def bits (x : Cube (Fintype.card P) 1) : P → Bool :=
  fun p ↦ if x (Fintype.equivFin P p) = 0 then false else true

private theorem missing_xor (x y : Cube (Fintype.card P) 1) :
    missing (fun p ↦ bits (P := P) x p ^^ bits y p) = hammingDistance x (reflect y) := by
  classical
  simp only [missing, card_filter, hammingDistance, differingCoordinates]
  rw [← Equiv.sum_comp (Fintype.equivFin P)
    (fun i ↦ if x i ≠ reflect y i then (1 : ℕ) else 0)]
  apply sum_congr rfl
  intro p _
  unfold bits reflect
  generalize x (Fintype.equivFin P p) = a
  generalize y (Fintype.equivFin P p) = b
  fin_cases a <;> fin_cases b <;> rfl

/-- The selected group elements cannot be near all-ones partners in both
mask families. The masks may act trivially at any subset of their sites. -/
theorem card_le (s : ℕ) (A : Finset G) (T₁ T₂ : (P → Bool) → G)
    (add₁ : ∀ u v, T₁ (fun p ↦ u p ^^ v p) = T₁ u * T₁ v)
    (add₂ : ∀ u v, T₂ (fun p ↦ u p ^^ v p) = T₂ u * T₂ v)
    (conflict : ∀ a ∈ A, ∀ u v, missing u < s → missing v < s →
      T₁ u * a ∈ A → T₂ v * a ∈ A → False) :
    A.card * s^6 ≤ 30*(Fintype.card P)^3 * Fintype.card G := by
  classical
  let act (T : (P → Bool) → G) (x : Cube (Fintype.card P) 1) : Equiv.Perm G :=
    Equiv.mulLeft (T (bits x))
  let R (T : (P → Bool) → G) (a b : G) := ∃ u, missing u < s ∧ T u * a = b
  have near (T : (P → Bool) → G) (add : ∀ u v, T (fun p ↦ u p ^^ v p) = T u * T v)
      (a : G) (x y : Cube (Fintype.card P) 1) (h : hammingDistance x (reflect y) < s) :
      R T (act T x a) (act T y a) := by
    let w (p : P) := bits y p ^^ bits x p
    refine ⟨w, ?_, ?_⟩
    · simpa only [w, Bool.xor_comm (bits y _) (bits x _), missing_xor] using h
    · change T w * (T (bits x) * a) = T (bits y) * a
      rw [← mul_assoc, ← add]
      congr 2
      funext p
      change ((bits y p ^^ bits x p) ^^ bits x p) = bits y p
      cases bits (P := P) y p <;> cases bits (P := P) x p <;> rfl
  have bound := OrbitConcentration.two_round_bound A (act T₁) (act T₂) (R T₁) (R T₂)
    (near T₁ add₁) (near T₂ add₂) (by
      intro a ha b hb c hc
      rintro ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact conflict a ha u v hu hv hb hc)
  convert bound using 1
  ring

end WeightedChains.DThree.OrbitMasks
