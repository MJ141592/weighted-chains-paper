import WeightedChains.DThree.DeepFaces.Endpoint
import WeightedChains.DThree.DeepFaces.Average

/-! A selected endpoint forces more than the available first-face deficit. -/

namespace WeightedChains.DThree.DeepFaces
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial
open WeightedChains.DThree.Truncated WeightedChains.DThree.TwoDiagonals Finset
open WeightedChains.DThree.ThirdDiagonal (excess)
noncomputable section

private theorem polynomial_score {m t : ℕ} (F : Finset (Word (m+(t+t)))) :
    score F (facePoly m t) = ∑ p, (planted (rotateBack F p)).card := by
  have q : facePoly m t = mon (middlePair t)*letters^m := by rw [middlePair_mon];rfl
  rw [q,mul_comm,← all_words,sum_mul,map_sum]
  simp_rw [← mon_append,score_mon,Diagonal.orbitSum]
  rw [sum_comm]
  simp only [planted,rotateBack,card_filter,mem_filter,mem_univ,true_and,Diagonal.marks]

private theorem lower_planted {m t k : ℕ} (p : Diagonal.Perm (m+(t+t))) :
    planted (rotateBack (lowerResidueFinset (m+(t+t)) 3 k) p) = lowerResidueFinset m 3 k := by
  ext y
  simp only [planted,rotateBack,lowerResidueFinset,mem_filter,mem_univ,true_and]
  have rot : rank (Diagonal.rotate p (Fin.append y (middlePair t))) = rank (Fin.append y (middlePair t)) :=
    Equiv.sum_comp p (fun i ↦ ((Fin.append y (middlePair t)) i).val)
  rw [rot,rank_join,middlePair_rank,show lowerMiddleRank (m+(t+t)) 3 = lowerMiddleRank m 3+3*t by
    dsimp [lowerMiddleRank]; omega]
  exact ⟨Nat.ModEq.add_right_cancel' _,fun h ↦ h.add_right _⟩

private theorem mean_to_excess {m t k d : ℕ} (F : Finset (Word (m+(t+t))))
    (avg : (m+(t+t))*(∑ p : Diagonal.Perm (m+(t+t)), (planted (rotateBack F p)).card) +
       d*permutationCount (m+(t+t))*t ≤ (m+(t+t))*permutationCount (m+(t+t))*(lowerResidueFinset m 3 k).card) :
    ((m+(t+t) : ℕ) : ℤ)* excess F k (facePoly m t) ≤ -(d:ℤ)*permutationCount (m+(t+t))*t := by
  rw [ThirdDiagonal.excess,polynomial_score,polynomial_score]
  simp only [lower_planted,sum_const,card_univ,nsmul_eq_mul]
  have h := (Int.ofNat_le.mpr avg)
  push_cast at h ⊢
  dsimp only [permutationCount] at *
  linarith

private theorem first_le_deep {m t k n : ℕ} (hm : 0 < m) (hk : 2≤k)
    (ht : 0 < t) (dim : n=m+(t+t)) (lim : n≤2*k+4) (F : Finset (Word n))
    (sep : KSeparated (F : Set (Word n)) k) :
    excess F k (facePoly (n-2) 1) ≤ excess F k (facePoly m t) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have dim' : n=(m+(u+u))+2 := by omega
  clear dim
  subst n
  simpa using first_face_score hm hk u (by omega) F sep

private theorem crossed {n t d q : ℕ} {ex : ℤ} (nPos : 0 < n)
    (gap : q*n < d*t) (bound : (n:ℤ)*ex ≤ -(d:ℤ)*permutationCount n*t) :
    ex < -(q:ℤ)*permutationCount n := by
  have pos : 0 < (permutationCount n :ℤ) := by exact_mod_cast Fintype.card_pos (α := Diagonal.Perm n)
  have large : (q:ℤ)*n < (d:ℤ)*t := by exact_mod_cast gap
  have strict := mul_lt_mul_of_pos_right large pos
  have product : (n:ℤ)*ex < (n:ℤ)*(-(q:ℤ)*permutationCount n) := by
    linarith only [bound,strict]
  exact lt_of_mul_lt_mul_left product (by exact_mod_cast nPos.le)

/-- On the fourth diagonal, a marked upper endpoint forces the expected
first middle-pair deficit above three whenever the separation is at least ten. -/
theorem even_endpoint_cost {t : ℕ} (large : 7≤t) (F : Finset (Word (10+(t+t))))
    (sep : KSeparated (F : Set (Word (10+(t+t)))) (t+3))
    {w : Word (10+(t+t))} (hw : w ∈ F) (i : Fin (10+(t+t))) (hi : 1 ≤ w i)
    (other : ∀ j, j ≠ i → w j=2) :
    excess F (t+3) (facePoly ((10+(t+t))-2) 1) < -(3:ℤ)*permutationCount (10+(t+t)) := by
  have deep := mean_to_excess F (even_average F sep (by omega) (by omega) hw i hi other)
  apply (first_le_deep (m := 10) (t := t) (by omega) (by omega) (by omega) rfl (by omega) F sep).trans_lt
  exact crossed (q := 3) (d := 14) (by omega) (by omega) deep

/-- On the third diagonal, the same marked endpoint forces the expected
first middle-pair deficit above one when the separation is at least eleven. -/
theorem odd_endpoint_cost {t : ℕ} (large : 7≤t) (F : Finset (Word (11+(t+t))))
    (sep : KSeparated (F : Set (Word (11+(t+t)))) (t+4))
    {w : Word (11+(t+t))} (hw : w ∈ F) (i : Fin (11+(t+t))) (hi : 1 ≤ w i)
    (other : ∀ j, j ≠ i → w j=2) :
    excess F (t+4) (facePoly ((11+(t+t))-2) 1) < -(1:ℤ)*permutationCount (11+(t+t)) := by
  have deep := mean_to_excess F (odd_average F sep (by omega) (by omega) hw i hi other)
  apply (first_le_deep (m := 11) (t := t) (by omega) (by omega) (by omega) rfl (by omega) F sep).trans_lt
  exact crossed (q := 1) (d := 4) (by omega) (by omega) deep

end
end WeightedChains.DThree.DeepFaces
