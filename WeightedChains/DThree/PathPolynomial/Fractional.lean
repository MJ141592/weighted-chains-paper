import WeightedChains.DThree.Eventual.Main

/-! Multiplication of the uncovered weights on disjoint coordinate blocks. -/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset
noncomputable section

/-- A local weighting of tests, expressed by its coverage at each vertex. -/
structure FractionalBlock (k b : ℕ) (q : ℝ) where
  coverage : Word b → ℝ
  lower : ∀ x, 1 - q ≤ coverage x
  upper : ∀ x, coverage x ≤ 1
  dual : ∀ g : Word b → ℝ, Admissible k g → ∑ x, coverage x * g x ≤ 0

theorem FractionalBlock.contracts {k b : ℕ} {q : ℝ} (C : FractionalBlock k b q)
    (s : ℕ) {n : ℕ} (hs : b*s ≤ n) : Contracts k n (q^s) := by
  have hq : 0 ≤ q := by linarith [C.lower 0, C.upper 0]
  induction s generalizing n with
  | zero =>
    intro g _
    simpa using sum_le_sum (s := univ) (fun x _ ↦ le_max_left (g x) 0)
  | succ s ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n = b+m := Nat.exists_eq_add_of_le (by rw [Nat.mul_succ] at hs; omega)
    let F := standard b m
    intro g hg
    let G (u : Word b) := ∑ v, g (F.equiv (u,v))
    let P (u : Word b) := ∑ v, max (g (F.equiv (u,v))) 0
    have hp (u) : 0 ≤ P u := sum_nonneg fun _ _ ↦ le_max_right _ _
    have ha (v : Word m) : Admissible k (fun u ↦ g (F.equiv (u,v))) := by
      intro T hT
      simpa only [sum_map, Blocks.left_apply] using hg _ (F.left_test v hT)
    have hneg : ∑ u, C.coverage u * G u ≤ 0 := by
      dsimp [G]
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_nonpos fun v _ ↦ C.dual _ (ha v)
    have hrem (u : Word b) : (1 - C.coverage u) * G u ≤ q^(s+1) * P u := by
      have h := ih (n := m) (by rw [Nat.mul_succ] at hs; omega) _ (hg.slice F u)
      calc
        _ ≤ (1 - C.coverage u) * (q^s * P u) :=
          mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (C.upper u))
        _ ≤ q * (q^s * P u) := mul_le_mul_of_nonneg_right (by linarith [C.lower u])
            (mul_nonneg (pow_nonneg hq _) (hp u))
        _ = _ := by rw [pow_succ]; ring
    have hspl (u : Word b) : G u = C.coverage u * G u + (1 - C.coverage u) * G u := by ring
    have he : ∑ x, g x = ∑ u, G u := F.sum_eq g
    rw [he, sum_congr rfl (fun u _ ↦ hspl u), sum_add_distrib,
      F.sum_eq (fun x ↦ max (g x) 0), mul_sum]
    exact (add_le_of_nonpos_left hneg).trans (sum_le_sum fun u _ ↦ hrem u)

end
end WeightedChains.DThree.Eventual
