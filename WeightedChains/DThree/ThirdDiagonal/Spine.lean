import WeightedChains.DThree.TwoDiagonals.Equality
import WeightedChains.DThree.TwoDiagonals.UniformBound

/-! The only exceptional leaves on the third diagonal. -/

namespace WeightedChains.DThree.ThirdDiagonal
open WeightedChains.Cube WeightedChains.DThree.Truncated WeightedChains.DThree.TwoDiagonals
open WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial Finset
noncomputable section

def excess {n : ℕ} (B : Finset (Word n)) (k : ℕ) (p : Poly) : ℤ :=
  (score B p : ℤ) - score (lowerResidueFinset n 3 k) p

theorem excess_add {n k : ℕ} (B : Finset (Word n)) (p q : Poly) :
    excess B k (p+q)=excess B k p+excess B k q := by simp [excess]; ring

private def term (e l s t j : ℕ) := binaryPoly e*(letters^l*middle^s*pair^t*pathPoly j)

private theorem split (e l s t j : ℕ) :
    term e (l+1) s t (j+1) = term e l s t (j+2)+term e l (s+1) t (j+1)+term e l s (t+1) j := by
  have base : letters*pathPoly (j+1)=pathPoly (j+2)+middle*pathPoly (j+1)+pair*pathPoly j :=
    four_letter_split _ _ _ _ j
  unfold term
  calc _ = binaryPoly e*(letters^l*middle^s*pair^t*(letters*pathPoly (j+1))) := by rw [pow_succ]; ring
       _ = _ := by rw [base,pow_succ middle,pow_succ pair]; ring

private theorem start (e l s t : ℕ) : term e (l+1) s t 0 = term e l s t 1 := by
  simp only [term,show pathPoly 0=1 by rfl,path_one,pow_succ,mul_one]; ring

private theorem good {n k : ℕ} (hk : 2 ≤ k) (lim : n ≤ 2*k+4) (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (e l s t j : ℕ) (dim : e+l+s+2*t+j=n)
    (seed : e ≤ k) (width : j ≤ k) (grown : 2 ≤ t+j) : excess B k (term e l s t j) ≤ 0 := by
  induction l generalizing s t j with
  | zero =>
    by_cases full : j=k
    · subst j
      obtain rfl : n=k+(e+(0+(s+(t+t)))) := by omega
      apply sub_nonpos.mpr
      apply Int.ofNat_le.mpr
      rw [term,← padded_profile]
      simp only [map_sum]
      apply sum_le_sum; intro w _
      apply sum_le_sum; intro v _
      apply sum_le_sum; intro h _
      rw [← trunc_top]
      exact full_cell B sep (fun x _ ↦ le_top _ _ x) _
    · have h := binary_term_of_span (s := s+e) (l := s) (u := 0) (e := e) (j := j) (t := t)
        B sep (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [pow_zero,mul_one] at h
      have id : term e 0 s t j=middle^s*binaryPoly e*pair^t*pathPoly j := by simp [term]; ring
      exact sub_nonpos.mpr (Int.ofNat_le.mpr (id ▸ h))
  | succ l ih =>
    by_cases full : j=k
    · subst j
      obtain rfl : n=k+(e+(l+1+(s+(t+t)))) := by omega
      apply sub_nonpos.mpr
      apply Int.ofNat_le.mpr
      rw [term,← padded_profile]
      simp only [map_sum]
      apply sum_le_sum; intro w _
      apply sum_le_sum; intro v _
      apply sum_le_sum; intro h _
      rw [← trunc_top]
      exact full_cell B sep (fun x _ ↦ le_top _ _ x) _
    · cases j with
      | zero => rw [start]; exact ih s t 1 (by omega) (by omega) (by omega)
      | succ j =>
        rw [split,excess_add,excess_add]
        have a := ih s t (j+2) (by omega) (by omega) (by omega)
        have b := ih (s+1) t (j+1) (by omega) (by omega) (by omega)
        have c := ih s (t+1) j (by omega) (by omega) (by omega)
        omega

def exceptional (j s : ℕ) := binaryPoly 2*middle^s*pathPoly j

private theorem stays {n k : ℕ} (hk : 2 ≤ k) (hn : n=2*k+3) (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (l s : ℕ) (dim : 2+(l+1)+s+1=n) :
    excess B k (term 2 (l+1) s 0 1) ≤
      excess B k (pair*exceptional 0 (s+l))+excess B k (exceptional 1 (s+l+1)) := by
  induction l generalizing s with
  | zero =>
    have g := good hk (by omega) B sep 2 0 s 0 2 (by omega) hk (by omega) (by omega)
    rw [split 2 0 s 0 0,excess_add,excess_add]
    have e₁ : term 2 0 (s+1) 0 1 = exceptional 1 (s+0+1) := by simp [term,exceptional,mul_assoc]
    have e₂ : term 2 0 s (0+1) 0 = pair*exceptional 0 (s+0) := by simp [term,exceptional]; ring
    rw [e₁,e₂]; norm_num only [Nat.zero_add]; omega
  | succ l ih =>
    have g := good hk (by omega) B sep 2 (l+1) s 0 2 (by omega) hk (by omega) (by omega)
    have d := good hk (by omega) B sep 2 l s 1 1 (by omega) hk (by omega) (by omega)
    have r := ih (s+1) (by omega)
    rw [split 2 (l+1) s 0 0,excess_add,excess_add,start]
    rw [show s+1+l=s+(l+1) by omega] at r
    norm_num only [Nat.zero_add]
    omega

/-- After reserving two complementary-pair slices, the residual surplus
is bounded by the two paths that stay at width one until the last step. -/
theorem surplus {k : ℕ} (hk : 2 ≤ k) (B : Finset (Word (2*k+3)))
    (sep : KSeparated (B : Set (Word (2*k+3))) k) :
    excess B k (letters^(2*k+3)) ≤ excess B k (pair*letters^(2*k+1))+
      excess B k ((X 1*X 2)*letters^(2*k+1))+
      excess B k (pair*exceptional 0 (2*k-1))+excess B k (exceptional 1 (2*k)) := by
  let m := 2*k
  have g (l s t j : ℕ) (dim : l+s+2*t+j=2*k+3) (width : j ≤ k) (grown : 2 ≤ t+j) :=
    good hk (by omega : 2*k+3 ≤ 2*k+4) B sep 0 l s t j (by omega) (by omega) width grown
  have a := g (m+1) 0 0 2 (by dsimp [m]) hk (by omega)
  have b := g m 1 0 2 (by dsimp [m]) hk (by omega)
  have d := g (m-1) 1 1 1 (by dsimp [m]; omega) (by omega) (by omega)
  have hh := stays hk rfl B sep (m-1) 0 (by dsimp [m]; omega)
  have pathZero : pathPoly 0=1 := rfl
  have binZero : binaryPoly 0=1 := rfl
  simp only [term,binZero,one_mul,pow_zero,pow_one,mul_one,path_one] at a b d hh
  have e : letters^(m+3) =
      letters^(m+1)*pathPoly 2 + pair*letters^(m+1) + letters^m*middle*pathPoly 2 +
      letters^(m-1)*middle*pair*letters +
      (X 1*X 2)*letters^(m+1) + binaryPoly 2*(letters^((m-1)+1)*letters) := by
    have hm : m-1+1=m := by dsimp [m]; omega
    rw [hm]
    rw [show letters^(m+3)=letters^(m-1)*letters^4 by rw [← pow_add]; congr 1; omega,
      show letters^(m+1)=letters^(m-1)*letters^2 by rw [← pow_add]; congr 1; omega,
      show letters^m=letters^(m-1)*letters by rw [← pow_succ,hm]]
    simp only [letters,middle,pair,pathPoly,basic,homogeneous,binaryPoly]
    ring
  change excess B k (letters^(m+3)) ≤ _
  rw [e]
  simp only [excess_add]
  dsimp only [m] at *
  simp only [Nat.zero_add,show 2*k-1+1=2*k by omega] at hh ⊢
  omega

end
end WeightedChains.DThree.ThirdDiagonal
