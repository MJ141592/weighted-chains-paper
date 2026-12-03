import WeightedChains.DThree.ThirdDiagonal.End

/-! Iterated complementary faces and the deficit from the central residue. -/

namespace WeightedChains.DThree.DeepFaces
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial
open WeightedChains.DThree.Truncated WeightedChains.DThree.TwoDiagonals Finset
noncomputable section

private theorem padded_seed {m k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (lim : m+2 ≤ 2*k+2)
    (B : Finset (Word (m+2))) (sep : KSeparated (B : Set (Word (m+2))) k) :
    score B (binaryPoly 2*letters^m) ≤ score (lowerResidueFinset (m+2) 3 k) (binaryPoly 2*letters^m) := by
  generalize hn : m+2 = n at *
  let A := lowerResidueFinset n 3 k
  let P (f : Poly) := score B (binaryPoly 2*f) ≤ score A (binaryPoly 2*f)
  apply CappedTails.capped_induction (X 0) (X 1) (X 2) (X 3) (k := k) (by omega) P
  · intro u v hu hv
    dsimp only [P] at *
    simpa only [mul_add,map_add] using (show score B (binaryPoly 2*u)+score B (binaryPoly 2*v) ≤ _
      from Nat.add_le_add hu hv)
  · intro l s t dim
    obtain rfl : n = k+(2+(l+(s+(t+t)))) := by omega
    change score B (binaryPoly 2*(letters^l*middle^s*pair^t*pathPoly k)) ≤
      score A (binaryPoly 2*(letters^l*middle^s*pair^t*pathPoly k))
    rw [← padded_profile]
    simp only [map_sum]
    apply sum_le_sum
    intro w _
    apply sum_le_sum
    intro v _
    apply sum_le_sum
    intro h _
    change _ ≤ score (lowerResidueFinset _ 3 k) _
    rw [← trunc_top]
    exact full_cell B sep (fun x _ ↦ le_top _ _ x) _
  · intro s t j dim width start
    have h := binary_term (l := s) (u := 0) (e := 2) (s := s+2) (t := t) (j := j) B sep
      (by omega) width (by omega) lim (by omega) (by omega)
    simp only [pow_zero,mul_one] at h
    dsimp only [P]
    change score B (binaryPoly 2*(middle^s*pair^t*pathPoly j)) ≤
      score A (binaryPoly 2*(middle^s*pair^t*pathPoly j))
    convert h using 2 <;> ring

/-- The central deficit bounds the sum of the deficits after reserving
one outer pair and one middle pair, in the orbit score normalization. -/
theorem seed_deficit {m k : ℕ} (hk : 2 ≤ k) (lim : m+3 ≤ 2*k+2)
    (F : Finset (Word (m+3))) (sep : KSeparated (F : Set (Word (m+3))) k) :
    let ex := ThirdDiagonal.excess F k
    ex (letters^(m+3)) ≤ ex (pair*letters^(m+1))+ex ((X 1*X 2)*letters^(m+1)) := by
  let ex := ThirdDiagonal.excess F k
  change ex _ ≤ ex _ + ex _
  have q (l s t j : ℕ) (dim : l+s+2*t+j=m+3) (width : j≤k) (start : s=0 ∨ 0<t+j) :
      ex (letters^l*middle^s*pair^t*pathPoly j) ≤ 0 :=
    sub_nonpos.mpr (Int.ofNat_le.mpr (four_term (by omega) lim F sep l s t j dim width start))
  have a := q (m+1) 0 0 2 (by omega) hk (by omega)
  have b := q m 1 0 2 (by omega) hk (by omega)
  have d := q m 1 1 0 (by omega) (by omega) (by omega)
  have h : ex (binaryPoly 2*letters^(m+1)) ≤ 0 :=
    sub_nonpos.mpr (Int.ofNat_le.mpr (padded_seed (m := m+1) hk (by omega) lim F sep))
  simp only [pow_zero,pow_one,mul_one,show pathPoly 0=1 by rfl] at a b d
  have pol : letters^(m+3) = letters^(m+1)*pathPoly 2+pair*letters^(m+1)+
      letters^m*middle*pathPoly 2+letters^m*middle*pair+
      binaryPoly 2*letters^(m+1)+(X 1*X 2)*letters^(m+1) := by
    have z : letters^(m+3)=letters^m*letters^3 := by rw [← pow_add]
    rw [z,pow_succ letters m]
    simp only [letters,middle,pair,pathPoly,basic,homogeneous,binaryPoly]
    ring
  rw [pol]
  dsimp only [ex] at *
  simp only [ThirdDiagonal.excess_add]
  omega

/-- Integral deficit in the original labelled cube. -/
def deficit {n : ℕ} (k : ℕ) (F : Finset (Word n)) : ℤ :=
  ((lowerResidueFinset n 3 k).card : ℤ)-F.card

/-- Sum over all placements of a middle pair; dividing by the number of
permutations gives the expectation on a uniform ordered pair of coordinates. -/
theorem middle_deficit {m k : ℕ} (hk : 2 ≤ k) (lim : m+3 ≤ 2*k+2)
    (F : Finset (Word (m+3))) (sep : KSeparated (F : Set (Word (m+3))) k) :
    (∑ p : Diagonal.Perm (m+3), deficit k (fibre F p (middlePair 1))) ≤
      (ThirdDiagonal.Orders (m+3) : ℤ)*deficit k F := by
  let A := lowerResidueFinset (m+3) 3 k
  have seed := seed_deficit hk lim F sep
  have d := fibre_bound (m := m+1) (by omega : 0<k) (by omega) F sep (paired 1)
    (by simp [paired_rank])
  simp only [paired_mon,pow_one] at d
  have outer : ThirdDiagonal.excess F k (pair*letters^(m+1)) ≤ 0 :=
    sub_nonpos.mpr (Int.ofNat_le.mpr d)
  have em : mon (middlePair 1)=X 1*X 2 := by simp [middlePair_mon]
  have e : ThirdDiagonal.excess F k ((X 1*X 2)*letters^(m+1)) =
      -(∑ p : Diagonal.Perm (m+3), deficit k (fibre F p (middlePair 1))) := by
    rw [ThirdDiagonal.excess,← em,fibre_score,fibre_score]
    simp only [fibre_lower _ _ (by simp [middlePair_rank] : rank (middlePair 1)=3),
      Nat.cast_sum,deficit,sum_sub_distrib]
    ring
  have full : ThirdDiagonal.excess F k (letters^(m+3)) =
      -(ThirdDiagonal.Orders (m+3) : ℤ)*deficit k F := by
    rw [ThirdDiagonal.excess,full_score,full_score]
    simp only [Nat.cast_mul,deficit,ThirdDiagonal.Orders]
    ring
  dsimp only at seed
  rw [full,e] at seed
  linarith

/-- Total deficit after sequentially fixing disjoint ordered pairs to one
and two. Each stage sums over permutations of the free coordinates. -/
def faceTotal (m k : ℕ) : (t : ℕ) → Finset (Word (m+2*t+1)) → ℤ
  | 0, F => deficit k F
  | t+1, F => ∑ p : Diagonal.Perm (m+2*t+3), faceTotal m k t (fibre F p (middlePair 1))

def faceCount (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => faceCount m t * ThirdDiagonal.Orders (m+2*t+3)

/-- Fixing any number of disjoint uniform middle pairs does not increase
the expected central deficit. The product of the factorials clears denominators. -/
theorem repeated_deficit {m k : ℕ} (hk : 2 ≤ k) (t : ℕ) (lim : m+2*t+1 ≤ 2*k+2)
    (F : Finset (Word (m+2*t+1))) (sep : KSeparated (F : Set (Word (m+2*t+1))) k) :
    faceTotal m k t F ≤ (faceCount m t : ℤ)*deficit k F := by
  induction t with
  | zero => simp only [faceTotal,faceCount,Nat.cast_one,one_mul]; rfl
  | succ t ih =>
    have h := middle_deficit (m := m+2*t) hk (by omega) F sep
    calc
      faceTotal m k (t+1) F ≤ ∑ p : Diagonal.Perm (m+2*t+3),
          (faceCount m t : ℤ)*deficit k (fibre F p (middlePair 1)) := by
        exact sum_le_sum fun p _ ↦ ih (by omega) _ (fibre_separated F sep p _)
      _ = (faceCount m t : ℤ)*∑ p : Diagonal.Perm (m+2*t+3),
          deficit k (fibre F p (middlePair 1)) := (mul_sum ..).symm
      _ ≤ (faceCount m t : ℤ)*((ThirdDiagonal.Orders (m+2*t+3) : ℤ)*deficit k F) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by simp only [faceCount,Nat.cast_mul,mul_assoc]

end
end WeightedChains.DThree.DeepFaces
