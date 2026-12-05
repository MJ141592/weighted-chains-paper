import WeightedChains.DThree.TriangleCover

/-! Finite weighted clique covers of labelled words, with arbitrary row size.
A row is given as a set, so its incidence is independent of the order in
which the words along its path were produced. -/

namespace WeightedChains.DThree.CliqueCover

open Finset WeightedChains.Cube WeightedChains.DThree.Eventual
open WeightedChains.DThree.TriangleCoupling

variable {ι : Type*} [Fintype ι] {n k : ℕ}

/-- Weight received by a word from all rows that contain it. -/
def incidence (row : ι → Finset (Word n)) (price : ι → ℕ) (x : Word n) : ℕ :=
  ∑ t, if x ∈ row t then price t else 0

/-- Every positively weighted row consists of pairwise conflicting words. -/
def IsCover (row : ι → Finset (Word n)) (price : ι → ℕ) (k : ℕ) : Prop :=
  ∀ t, 0 < price t → ∀ x ∈ row t, ∀ y ∈ row t, x ≠ y → WordConflict k x y

theorem incidence_sum_le (row : ι → Finset (Word n)) (price : ι → ℕ)
    (cliques : IsCover row price k) (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    ∑ x ∈ B, incidence row price x ≤ ∑ t, price t := by
  simp only [incidence, sum_comm (s := B)]
  apply sum_le_sum
  intro t _
  by_cases hz : price t = 0
  · simp [hz]
  have bound : (B.filter (fun x ↦ x ∈ row t)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have ⟨hxB, hxrow⟩ := mem_filter.mp hx
    have ⟨hyB, hyrow⟩ := mem_filter.mp hy
    rcases cliques t (Nat.pos_of_ne_zero hz) x hxrow y hyrow ne with ⟨_, le | ge, near⟩
    · exact near.not_gt (sep hxB hyB le ne)
    · rw [hammingDistance_comm] at near
      exact near.not_gt (sep hyB hxB ge (Ne.symm ne))
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, one_mul] using
    Nat.mul_le_mul_right (price t) bound

/-- Uniformly cover every member at a positive integer scale. Equality
excludes every word in any specified set whose incidence is strictly higher.
This applies to a full endpoint residue in a four-phase coupling. -/
theorem card_and_exclusion (row : ι → Finset (Word n)) (price : ι → ℕ)
    (cliques : IsCover row price k) (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    {unit budget : ℕ} (pos : 0 < unit) (cost : ∑ t, price t ≤ budget * unit)
    (covers : ∀ x ∈ B, unit ≤ incidence row price x)
    (strict : Finset (Word n)) (higher : ∀ x ∈ strict, unit < incidence row price x) :
    B.card ≤ budget ∧ (B.card = budget → Disjoint B strict) := by
  have spent := (incidence_sum_le row price cliques B sep).trans cost
  have base : ∑ _x ∈ B, unit = B.card * unit := by simp
  constructor
  · have bound := (sum_le_sum covers).trans spent
    rw [base] at bound
    exact Nat.le_of_mul_le_mul_right bound pos
  · intro eq
    apply disjoint_left.mpr
    intro x hx hs
    have excess := sum_lt_sum covers ⟨x, hx, higher x hs⟩
    rw [base, eq] at excess
    exact (excess.trans_le spent).false

end WeightedChains.DThree.CliqueCover
