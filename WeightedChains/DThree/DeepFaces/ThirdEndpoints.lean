import WeightedChains.DThree.DeepFaces.EndpointCost

/-! Both marked endpoints are absent from every third-diagonal maximizer. -/

namespace WeightedChains.DThree.DeepFaces
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Truncated
open WeightedChains.DThree.TwoDiagonals WeightedChains.DThree.ThirdDiagonal Finset
noncomputable section

private theorem budget {n k : ℕ} (dim : n=2*k+3) (hk : 2≤k) (F : Finset (Word n))
    (sep : KSeparated (F : Set (Word n)) k) (best : (lowerResidueFinset n 3 k).card ≤ F.card) :
    -(permutationCount n :ℤ) ≤ excess F k (facePoly (n-2) 1) := by
  subst n
  have aggregate := surplus hk F sep
  have paired := paired_charge hk F sep
  have single := cost (j := 1) (s := 2*k) hk (by omega) (by omega) (by omega) F sep
  have nonneg : 0 ≤ excess F k (letters^(2*k+3)) := by
    apply sub_nonneg.mpr
    apply Int.ofNat_le.mpr
    rw [full_score,full_score]
    exact Nat.mul_le_mul_left _ best
  simp only [facePoly,pow_one,show 2*k+3-2=2*k+1 by omega]
  change -(Orders (2*k+3) : ℤ) ≤ _
  omega

/-- In odd dimension, a family as large as the central residue excludes every
word which is two off its marked coordinate and at least one at the mark. -/
theorem third_upper_absent {t : ℕ} (large : 7≤t) (F : Finset (Word (11+(t+t))))
    (sep : KSeparated (F : Set (Word (11+(t+t)))) (t+4))
    (best : (lowerResidueFinset (11+(t+t)) 3 (t+4)).card ≤ F.card)
    (w : Word (11+(t+t))) (i : Fin (11+(t+t))) (hi : 1 ≤ w i)
    (other : ∀ j, j ≠ i → w j=2) : w ∉ F := by
  intro hw
  have lower := budget (by omega) (by omega) F sep best
  have upper := odd_endpoint_cost large F sep hw i hi other
  rw [neg_mul,one_mul] at upper
  exact upper.not_ge lower

/-- Reflection gives the corresponding exclusion for words equal to one
off the mark and at most two at the mark. -/
theorem third_lower_absent {t : ℕ} (large : 7≤t) (F : Finset (Word (11+(t+t))))
    (sep : KSeparated (F : Set (Word (11+(t+t)))) (t+4))
    (best : (lowerResidueFinset (11+(t+t)) 3 (t+4)).card ≤ F.card)
    (w : Word (11+(t+t))) (i : Fin (11+(t+t))) (hi : w i ≤ 2)
    (other : ∀ j, j ≠ i → w j=1) : w ∉ F := by
  intro hw
  have upper := third_upper_absent large (reflectFinset F) (kSeparated_reflectFinset sep)
    (by rwa [card_reflectFinset]) (reflect w) i
  apply upper
  · change 1 ≤ ((reflect w i).val)
    rw [reflect_apply]
    change (w i).val ≤ 2 at hi
    omega
  · intro j ne
    apply Fin.ext
    rw [reflect_apply,other j ne]
    rfl
  · exact mem_reflectFinset_iff.mpr (by simpa only [reflect_reflect] using hw)

end
end WeightedChains.DThree.DeepFaces
