import WeightedChains.DThree.PhaseAverages

/-!
# Equality from perturbing a background

A change of a background price adds equal mass to the three completions,
restricted to the relevant orientation and band. Compensate separately
in every phase using a fixed distribution there. If the price can be
changed in either direction, a maximum family must be indifferent to the
change. The three-coordinate lemma then recovers its phase averages.
-/
namespace WeightedChains.DThree.SquareCover
open WeightedChains.Cube Eventual Finset BandTransport
noncomputable section
variable {n k : ℕ}

def pointChange (band : Phase k → Prop) (q : Phase k → Word n → ℝ)
    (s : Fin 2) (y z : Word n) : ℝ := by
  classical
  exact if side y = s ∧ band (phase k y) then avg {z} y - q (phase k y) z else 0

def change (band : Phase k → Prop) (q : Phase k → Word n → ℝ)
    (s : Fin 2) (x : Word n) (i : Fin n) (z : Word n) :=
  ∑ a, pointChange band q s (line s x i a) z

/-- Price changes may have different magnitudes in the two directions.
Only the sign of the change matters. -/
def Adjustable (band : Phase k → Prop) (q : Phase k → Word n → ℝ)
    (g : Word n → ℝ) (cost : ℝ) : Prop :=
  ∀ s x i (ε : ℝ), ε ≠ 0 → ∃ (t : ℝ) (M : Measure n k), 0 < ε*t ∧ M.cost ≤ cost ∧
    ∀ z, band (phase k z) → g z + t * change band q s x i z ≤ M.load z

theorem Adjustable.annihilate {band : Phase k → Prop} {q : Phase k → Word n → ℝ}
    {g : Word n → ℝ} {cost : ℝ} (flex : Adjustable band q g cost)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (sub : ∀ z ∈ B, band (phase k z)) (sat : cost ≤ ∑ z ∈ B, g z)
    (s : Fin 2) (x : Word n) (i : Fin n) : ∑ z ∈ B, change band q s x i z = 0 := by
  by_contra ne
  obtain ⟨t,M,pos,paid,above⟩ := flex s x i _ ne
  have h := ((sum_le_sum fun z hz ↦ above z (sub z hz)).trans (M.bound sep)).trans paid
  rw [sum_add_distrib,←mul_sum] at h
  linarith only [pos,h,sat]

/-- The correction distributions can be arbitrary on the peaks. Away
from them they must be supported on words with strict coverage. -/
theorem Adjustable.hits {band : Phase k → Prop} {q : Phase k → Word n → ℝ}
    {g : Word n → ℝ} {cost : ℝ} (flex : Adjustable band q g cost)
    (hk : 3 ≤ k) (hn : 5 ≤ n)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (large : (lowerResidueFinset n 3 k).card ≤ B.card)
    (sub : ∀ z ∈ B, band (phase k z)) (sat : cost ≤ ∑ z ∈ B, g z)
    (away : ∀ r, ¬Peak n r → ∀ z ∈ B, q r z = 0) : Hits k B := by
  classical
  let f (r : Phase k) := if band r then ∑ z ∈ B, q r z else 0
  apply hits_of_phase_averages (by omega) (by omega) sep large f
  intro x
  by_cases h : band (phase k x)
  · let s := side x
    let v (y : Word n) := ∑ z ∈ B, pointChange band q s y z
    have sums (y : Word n) (i : Fin n) : ∑ a, v (line s y i a) = 0 := by
      unfold v
      rw [sum_comm]
      exact flex.annihilate sep sub sat s y i
    have eval (y : Word n) (hy : side y = s ∧ band (phase k y)) :
        v y = avg B y - f (phase k y) := by
      simp only [v,pointChange,if_pos hy,sum_sub_distrib,singleton_sum,f,if_pos hy.2]
    have nonneg (y : Word n) (hy : v y < 0) : Peak n (phase k y) := by
      by_contra off
      by_cases a : side y = s ∧ band (phase k y)
      · have zero : f (phase k y) = 0 := by
          rw [show f (phase k y) = _ from if_pos a.2]
          exact sum_eq_zero (away _ off)
        rw [eval y a,zero,sub_zero] at hy
        exact hy.not_ge (by unfold avg; positivity)
      · simp [v,pointChange,a] at hy
    have zero := line_rigidity hn hk s v sums nonneg x rfl
    rw [eval x ⟨rfl,h⟩] at zero
    exact sub_eq_zero.mp zero
  · rw [show f (phase k x) = 0 from if_neg h]
    exact avg_zero_of_phase (k := k) fun y hy eq ↦ h (eq ▸ sub y hy)

end
end WeightedChains.DThree.SquareCover
