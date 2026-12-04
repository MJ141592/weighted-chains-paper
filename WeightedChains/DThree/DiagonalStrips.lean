import WeightedChains.DThree.DeepFaces.Deficit

/-!
# Reducing the extremal bound to short strips

After reserving the two complementary faces, only paths with
`2 * (k + j + t) < n` can have unpaid tails. The reduction applies in
every dimension and to arbitrary labelled separated families.
-/

namespace WeightedChains.DThree.DiagonalStrips

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial
open WeightedChains.DThree.Truncated WeightedChains.DThree.TwoDiagonals
open WeightedChains.DThree.ThirdDiagonal Finset

noncomputable section

/-- Only the Boolean and distinguished two-letter profiles are needed.
The degree `s` counts the remaining independent binary coordinates. -/
def StripBound {n : ℕ} (F : Finset (Word n)) (k : ℕ) : Prop :=
  ∀ e s t j : ℕ, (e = 0 ∨ e = 2) → e+s+2*t+j = n → j < k →
    0 < j+t → 2*(k+j+t) < n →
    excess F k (binaryPoly e*(middle^s*pair^t*pathPoly j)) ≤ 0

private theorem paid {n k : ℕ} (hk : 2 ≤ k) (F : Finset (Word n))
    (sep : KSeparated (F : Set (Word n)) k) (strips : StripBound F k)
    {e : ℕ} (profile : e = 0 ∨ e = 2) (room : e < n)
    (l s t j : ℕ) (dim : e+l+s+2*t+j=n) (width : j ≤ k) (started : s=0 ∨ 0<t+j) :
    excess F k (binaryPoly e*(letters^l*middle^s*pair^t*pathPoly j)) ≤ 0 := by
  let P (p : Poly) := excess F k (binaryPoly e*p) ≤ 0
  apply CappedTails.induction_from (X 0) (X 1) (X 2) (X 3) (n := n-e)
    (show 0 < k by omega) P _ _ _ l s t j (by omega) width started
  · intro p q hp hq
    dsimp only [P] at *
    rw [mul_add,excess_add]
    omega
  · intro l s t dim
    obtain rfl : n = k+(e+(l+(s+(t+t)))) := by omega
    apply sub_nonpos.mpr
    apply Int.ofNat_le.mpr
    change score F (binaryPoly e*(letters^l*middle^s*pair^t*pathPoly k)) ≤
      score _ (binaryPoly e*(letters^l*middle^s*pair^t*pathPoly k))
    rw [← padded_profile]
    simp only [map_sum]
    apply sum_le_sum; intro _ _
    apply sum_le_sum; intro _ _
    apply sum_le_sum; intro _ _
    rw [← trunc_top]
    exact full_cell F sep (fun x _ ↦ le_top _ _ x) _
  · intro s t j dim width reached
    change excess F k (binaryPoly e*(middle^s*pair^t*pathPoly j)) ≤ 0
    by_cases long : 2*(k+j+t) < n
    · exact strips e s t j profile (by omega) width (by omega) long
    have hk' : e ≤ k := by rcases profile with rfl | rfl <;> omega
    have h := binary_term_of_span (l := s) (u := 0) (e := e) (s := s+e)
      (t := t) (j := j) F sep (by omega) width (by omega) (by omega) (by omega)
    simp only [pow_zero,mul_one] at h
    apply sub_nonpos.mpr
    apply Int.ofNat_le.mpr
    convert h using 2 <;> ring

/-- In any dimension, a bound for all exceptional strips pays the entire
seed apart from the two indicated complementary faces. -/
theorem seed_of_strips {m k : ℕ} (hk : 2 ≤ k) (F : Finset (Word (m+3)))
    (sep : KSeparated (F : Set (Word (m+3))) k) (strips : StripBound F k) :
    excess F k (letters^(m+3)) ≤ excess F k (pair*letters^(m+1))+
      excess F k ((X 1*X 2)*letters^(m+1)) := by
  have q := @paid (m+3) k hk F sep strips
  have a := q (e := 0) (Or.inl rfl) (by omega) (m+1) 0 0 2 (by omega) hk (by omega)
  have b := q (e := 0) (Or.inl rfl) (by omega) m 1 0 2 (by omega) hk (by omega)
  have d := q (e := 0) (Or.inl rfl) (by omega) m 1 1 0 (by omega) (by omega) (by omega)
  have h := q (e := 2) (Or.inr rfl) (by omega) (m+1) 0 0 0 (by omega) (by omega) (by omega)
  simp only [show binaryPoly 0=1 by rfl,show pathPoly 0=1 by rfl,one_mul,pow_zero,pow_one,mul_one] at a b d h
  have split : letters^(m+3) = letters^(m+1)*pathPoly 2+pair*letters^(m+1)+
      letters^m*middle*pathPoly 2+letters^m*middle*pair+
      binaryPoly 2*letters^(m+1)+(X 1*X 2)*letters^(m+1) := by
    rw [show letters^(m+3)=letters^m*letters^3 by rw [← pow_add],pow_succ letters m]
    simp only [letters,middle,pair,pathPoly,basic,homogeneous,binaryPoly]
    ring
  rw [split]
  simp only [excess_add]
  omega

private theorem face_excess {m k : ℕ}
    (previous : ∀ G : Finset (Word (m+1)), KSeparated (G : Set (Word (m+1))) k →
      G.card ≤ (lowerResidueFinset (m+1) 3 k).card)
    (F : Finset (Word (m+3))) (sep : KSeparated (F : Set (Word (m+3))) k)
    (z : Word 2) (hr : rank z = 3) : excess F k (mon z*letters^(m+1)) ≤ 0 := by
  apply sub_nonpos.mpr
  apply Int.ofNat_le.mpr
  rw [fibre_score,fibre_score]
  apply sum_le_sum
  intro p _
  rw [fibre_lower p z hr]
  exact previous _ (fibre_separated F sep p z)

/-- A lower-dimensional cardinality bound and payment of the indicated
strips suffice for the cardinality theorem at the next dimension of
the same parity. -/
theorem cardinality_of_strips {m k : ℕ} (hk : 2 ≤ k)
    (previous : ∀ G : Finset (Word (m+1)), KSeparated (G : Set (Word (m+1))) k →
      G.card ≤ (lowerResidueFinset (m+1) 3 k).card)
    (F : Finset (Word (m+3))) (sep : KSeparated (F : Set (Word (m+3))) k)
    (strips : StripBound F k) : F.card ≤ (lowerResidueFinset (m+3) 3 k).card := by
  have d := face_excess previous F sep (paired 1) (by simp [paired_rank])
  have e := face_excess previous F sep (middlePair 1) (by simp [middlePair_rank])
  simp only [paired_mon,middlePair_mon,pow_one] at d e
  have bound := (seed_of_strips hk F sep strips).trans (add_nonpos d e)
  unfold ThirdDiagonal.excess at bound
  rw [full_score,full_score] at bound
  exact (Nat.mul_le_mul_left_iff (Fintype.card_pos (α := Diagonal.Perm (m+3)))).mp
    (Int.ofNat_le.mp (sub_nonpos.mp bound))

/-- Paying the strips forces each individual complementary face of
a maximizing family to attain the lower-dimensional bound. -/
theorem face_optimal_of_strips {m k : ℕ} (hk : 2 ≤ k)
    (previous : ∀ G : Finset (Word (m+1)), KSeparated (G : Set (Word (m+1))) k →
      G.card ≤ (lowerResidueFinset (m+1) 3 k).card)
    (F : Finset (Word (m+3))) (sep : KSeparated (F : Set (Word (m+3))) k)
    (strips : StripBound F k) (maximal : F.card = (lowerResidueFinset (m+3) 3 k).card)
    (p : Diagonal.Perm (m+3)) (z : Word 2) (hr : rank z=3) :
    (fibre F p z).card = (lowerResidueFinset (m+1) 3 k).card := by
  have d := face_excess previous F sep (paired 1) (by simp [paired_rank])
  have e := face_excess previous F sep (middlePair 1) (by simp [middlePair_rank])
  simp only [paired_mon,middlePair_mon,pow_one] at d e
  have seed := seed_of_strips hk F sep strips
  have tie : excess F k (letters^(m+3)) = 0 := by
    simp only [ThirdDiagonal.excess,full_score,maximal,sub_self]
  have kinds : mon z = pair ∨ mon z = X 1*X 2 := by
    have digits : (z 0).val+(z 1).val=3 := by simpa [rank,Fin.sum_univ_two] using hr
    rw [mon,Fin.prod_univ_two]
    generalize ha : z 0 = a at *
    generalize hb : z 1 = b at *
    fin_cases a <;> fin_cases b <;> norm_num at digits <;> simp [pair,mul_comm]
  have h : excess F k (mon z*letters^(m+1)) = 0 := by
    rcases kinds with h | h <;> rw [h] <;> omega
  have same := Int.ofNat_inj.mp (sub_eq_zero.mp h)
  rw [fibre_score,fibre_score] at same
  have le (q : Diagonal.Perm (m+3)) : (fibre F q z).card ≤
      (fibre (lowerResidueFinset (m+3) 3 k) q z).card := by
    rw [fibre_lower q z hr]
    exact previous _ (fibre_separated F sep q z)
  have eqp := (sum_eq_sum_iff_of_le (fun q _ ↦ le q)).mp same p (mem_univ _)
  rwa [fibre_lower p z hr] at eqp

/-- A reduction of both extremal assertions to the exceptional strips
above twice the separation. The strip hypothesis is needed only for
families at least as large as the central candidate. -/
theorem extremal_of_strips {m k : ℕ} (hk : 2 ≤ k) (wide : 2*k < m+3)
    (room : m+3+2 ≤ 4*k)
    (previous : ∀ G : Finset (Word (m+1)), KSeparated (G : Set (Word (m+1))) k →
      G.card ≤ (lowerResidueFinset (m+1) 3 k).card)
    (classified : CentralOnly (m+1) k)
    (pay : ∀ G : Finset (Word (m+3)), KSeparated (G : Set (Word (m+3))) k →
      (lowerResidueFinset (m+3) 3 k).card ≤ G.card → StripBound G k) :
    (∀ F : Finset (Word (m+3)), KSeparated (F : Set (Word (m+3))) k →
      F.card ≤ (lowerResidueFinset (m+3) 3 k).card) ∧ CentralOnly (m+3) k := by
  have upper (F : Finset (Word (m+3))) (sep : KSeparated (F : Set (Word (m+3))) k) :
      F.card ≤ (lowerResidueFinset (m+3) 3 k).card := by
    rcases le_total F.card (lowerResidueFinset (m+3) 3 k).card with small | large
    · exact small
    · exact cardinality_of_strips hk previous F sep (pay F sep large)
  refine ⟨upper,?_⟩
  intro F sep eq
  have optimal := face_optimal_of_strips hk previous F sep (pay F sep eq.ge) eq
  obtain ⟨r,mid,rule⟩ := common_orientation hk (by omega) F (fun _ ↦ True)
    (fun f ↦ ⟨f,trivial,rfl⟩) (by
      intro f
      apply face_choice_of F sep classified f.val
      intro p
      exact optimal p _ (by simp [rank,Fin.sum_univ_two,f.val.sum]))
  have pin (x : Word (m+3)) (hr : rank x=r) (paired : Paired x) : x ∈ F := by
    obtain ⟨f,hf⟩ := paired
    exact (rule f trivial x hf).mpr (hr ▸ Nat.ModEq.refl _)
  have bounds : 3*(m+3) ≤ 2*r+1 ∧ 2*r ≤ 3*(m+3)+1 := by
    rcases mid with h | h <;> dsimp [lowerMiddleRank,upperMiddleRank] at h <;> omega
  have full := (filled_of_paired (by omega) hk room bounds.1 bounds.2 F sep eq pin upper).1
  have unique := (full_middle_rigidity_four_k F wide (by omega) bounds.2 bounds.1 full sep).2
  rcases mid with h | h
  · subst r
    exact Or.inl (unique eq)
  · subst r
    exact Or.inr (unique (eq.trans (card_lowerResidueFinset_eq_card_upperResidueFinset ..)))

end
end WeightedChains.DThree.DiagonalStrips
