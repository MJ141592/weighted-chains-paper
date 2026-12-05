import WeightedChains.DThree.AntipodalConcentration

/-! Averaging the antipodal bound along bijections of a finite space. -/

namespace WeightedChains.DThree.OrbitConcentration
open WeightedChains.Cube Finset

/-- A bad set whose mask fibres avoid their reflections has small density
in the whole permutation space. Each fixed mask preserves counting measure. -/
theorem card_mul_pow_six_le {α : Type*} [Fintype α] [DecidableEq α] {m s : ℕ}
    (act : Cube m 1 → Equiv.Perm α) (D : Finset α)
    (sep : ∀ a x y, act x a ∈ D → act y a ∈ D →
      s ≤ hammingDistance x (reflect y)) :
    D.card * s^6 ≤ 15*m^3*Fintype.card α := by
  classical
  let fibre (a : α) := univ.filter fun x : Cube m 1 ↦ act x a ∈ D
  have each (a : α) : (fibre a).card * s^6 ≤ 15*m^3*2^m :=
    AntipodalConcentration.card_mul_pow_six_le _ fun x hx y hy ↦
      sep a x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have count (x : Cube m 1) : ∑ a : α, (if act x a ∈ D then 1 else 0 : ℕ) = D.card := by
    rw [Equiv.sum_comp (act x) (fun a ↦ if a ∈ D then (1:ℕ) else 0)]
    simp
  have fibres : ∑ a, (fibre a).card = 2^m * D.card := by
    simp only [fibre, card_filter]
    rw [sum_comm]
    simp [count, Cube]
  have bound := sum_le_sum (s := univ) (fun a _ ↦ each a)
  rw [← sum_mul, fibres] at bound
  simp only [sum_const, card_univ, smul_eq_mul] at bound
  have h : (D.card * s^6) * 2^m ≤ (15*m^3*Fintype.card α) * 2^m := by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using bound
  exact Nat.le_of_mul_le_mul_right h (by positivity)

/-- If a common point of two mask orbits cannot have a selected close-to-antipodal
partner in each orbit, the two fibre estimates bound its frequency. -/
theorem two_round_bound {α : Type*} [Fintype α] [DecidableEq α] {m₁ m₂ s : ℕ}
    (A : Finset α) (act₁ : Cube m₁ 1 → Equiv.Perm α) (act₂ : Cube m₂ 1 → Equiv.Perm α)
    (R₁ R₂ : α → α → Prop)
    (near₁ : ∀ a x y, hammingDistance x (reflect y) < s → R₁ (act₁ x a) (act₁ y a))
    (near₂ : ∀ a x y, hammingDistance x (reflect y) < s → R₂ (act₂ x a) (act₂ y a))
    (conflict : ∀ a ∈ A, ∀ u ∈ A, ∀ v ∈ A, R₁ a u → R₂ a v → False) :
    A.card * s^6 ≤ 15*(m₁^3+m₂^3)*Fintype.card α := by
  classical
  let bad (R : α → α → Prop) := A.filter fun a ↦ ∀ u ∈ A, ¬ R a u
  have estimate {m : ℕ} (act : Cube m 1 → Equiv.Perm α) (R : α → α → Prop)
      (near : ∀ a x y, hammingDistance x (reflect y) < s → R (act x a) (act y a)) :
      (bad R).card * s^6 ≤ 15*m^3*Fintype.card α := by
    apply card_mul_pow_six_le act
    intro a x y hx hy
    apply Nat.le_of_not_gt
    intro h
    exact (mem_filter.mp hx).2 _ (mem_filter.mp hy).1 (near a x y h)
  have cover : A ⊆ bad R₁ ∪ bad R₂ := by
    intro a ha
    by_cases h : ∀ u ∈ A, ¬ R₁ a u
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · push Not at h
      obtain ⟨u, hu, hau⟩ := h
      exact mem_union_right _ (mem_filter.mpr ⟨ha, fun v hv ↦ conflict a ha u hu v hv hau⟩)
  calc
    _ ≤ ((bad R₁).card+(bad R₂).card)*s^6 :=
      Nat.mul_le_mul_right _ ((card_le_card cover).trans (card_union_le ..))
    _ ≤ 15*m₁^3*Fintype.card α + 15*m₂^3*Fintype.card α := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (estimate act₁ R₁ near₁) (estimate act₂ R₂ near₂)
    _ = _ := by ring

end WeightedChains.DThree.OrbitConcentration
