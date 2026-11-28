import WeightedChains.DThree.Eventual.Packing
import WeightedChains.DThree.Eventual.LocalRigidity

/-! A basis of local chain indicators suffices to recognise every local defect. -/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset

noncomputable section

structure Recognises (k : ℕ) (S : Finset (Finset (Word (k+1)))) : Prop where
  valid : ∀ T ∈ S, Test k T
  hits : ∀ B : Finset (Word (k+1)), (∀ T ∈ S, (T.filter (· ∈ B)).card = 1) → Hits k B

/-- The detection bound uses at most the dimension of the vector space of
functions on a local box, independently of the total number of paths. -/
theorem exists_small_tests (k : ℕ) : ∃ S, Recognises k S ∧ S.card ≤ 4^(k+1) := by
  classical
  let V := Word (k+1) → ℝ
  let v (T : Finset (Word (k+1))) : V := mark (· ∈ T)
  let allTests : Set (Finset (Word (k+1))) := {T | Test k T}
  obtain ⟨s,hs,_,hspan,hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (R := ℝ) (v := v)) (Set.empty_subset allTests)
  refine ⟨s.toFinset, ⟨fun T hT ↦ hs (by simpa using hT), ?_⟩, ?_⟩
  · intro B hB T hT
    let L := dotProductEquiv ℝ (Word (k+1)) (excess B k 0)
    have eval (U : Finset (Word (k+1))) (hU : Test k U) :
        L (v U) = ((U.filter (· ∈ B)).card : ℝ) - 1 := by
      change ∑ x, excess B k 0 x * mark (· ∈ U) x = _
      simp only [mark, mul_ite, mul_one, mul_zero, ← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter]
      simp only [excess, sum_sub_distrib, sum_mark, hU.card_family, Nat.cast_one, filter_mem_eq_inter]
    have hker : Submodule.span ℝ (v '' s) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨U,hU,rfl⟩
      change L (v U) = 0
      rw [eval U (hs hU), hB U (by simpa using hU)]
      norm_num
    have hzero := hker (hspan (Set.mem_image_of_mem v hT))
    rw [LinearMap.mem_ker, eval T hT] at hzero
    exact_mod_cast sub_eq_zero.mp hzero
  · have hc := hli.fintype_card_le_finrank
    simpa [V, Module.finrank_pi, word_card] using hc

end
end WeightedChains.DThree.Eventual
