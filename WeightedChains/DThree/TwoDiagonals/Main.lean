import WeightedChains.DThree.TwoDiagonals.Rectangles

/-! The central residue maximizes cardinality throughout n ≤ 2k+2.
The second capped expansion runs on the middle letters of each short term. -/

namespace WeightedChains.DThree.TwoDiagonals
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial
open WeightedChains.SupportBands WeightedChains.DThree.Truncated Finset
noncomputable section

/-- A Boolean path either reaches length L and freezes the remaining digits
or ends as a symmetric path with one frozen 1 and 2 per downward step. -/
theorem binary_from {R : Type*} [CommSemiring R] (x y : R) {s L : ℕ}
    (hL : 0 < L) (P : R → Prop) (add : ∀ {u v}, P u → P v → P (u+v))
    (terminal : ∀ l u e, l+2*u+e = s → e ≤ L → (l=0 ∨ e=L) →
      P ((x+y)^l*(x*y)^u*homogeneous x y e))
    (l u e : ℕ) (dim : l+2*u+e=s) (width : e ≤ L) : P ((x+y)^l*(x*y)^u*homogeneous x y e) := by
  induction l generalizing u e with
  | zero => exact terminal 0 _ _ dim width (Or.inl rfl)
  | succ l ih =>
    rcases eq_or_lt_of_le width with rfl | lt
    · exact terminal _ _ _ dim le_rfl (Or.inr rfl)
    · cases e with
      | zero =>
        have h := ih u 1 (by omega) hL
        convert h using 1
        simp only [homogeneous,mul_one,pow_succ]
        ring
      | succ e =>
        have up := ih u (e+2) (by omega) (by omega)
        have down := ih (u+1) e (by omega) (by omega)
        convert add up down using 1
        calc
          _ = (x+y)^l*(x*y)^u*((x+y)*homogeneous x y (e+1)) := by rw [pow_succ]; ring
          _ = _ := by rw [homogeneous_split,pow_succ (x*y)]; ring


def middlePair (u : ℕ) : Word (u+u) := Fin.append (fun _ : Fin u ↦ 1) (fun _ : Fin u ↦ 2)

theorem middlePair_rank (u : ℕ) : rank (middlePair u) = 3*u := by
  rw [middlePair,rank_join]
  simp [rank]; omega

theorem middlePair_mon (u : ℕ) : mon (middlePair u) = (X 1*X 2)^u := by
  rw [middlePair,mon_append]
  simp [mon,mul_pow]

def frozen {l : ℕ} (u t : ℕ) (v : Cube l 1) : Word (l+((u+u)+(t+t))) :=
  Fin.append (middleWord v) (Fin.append (middlePair u) (paired t))

theorem frozen_rank {l : ℕ} (u t : ℕ) (v : Cube l 1) :
    rank (frozen u t v) = l+rank v+3*u+3*t := by
  simp only [frozen,rank_join,middle_rank,middlePair_rank,paired_rank]; omega

theorem grid_sum (j l u t e : ℕ) :
    (∑ v : Cube l 1, pathPoly j*binaryPoly e*mon (frozen u t v)) =
      middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j := by
  simp only [frozen,mon_append,middlePair_mon,paired_mon]
  simp_rw [← mul_sum,← sum_mul,middle_words]
  ring

theorem binary_term_of_span {n s t j k l u e : ℕ} (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (dim : s+2*t+j=n)
    (width : j < k) (span : s+3*j ≤ 2*(k+2*j)) :
    l+2*u+e=s → e ≤ k+2*j →
    score B (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j) ≤
      score (lowerResidueFinset n 3 k) (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j) := by
  let A := lowerResidueFinset n 3 k
  let P (f : Poly) := score B (f*pair^t*pathPoly j) ≤ score A (f*pair^t*pathPoly j)
  apply binary_from (X 1) (X 2) (L := k+2*j) (by omega) P
  · intro f g hf hg
    dsimp only [P] at *
    simpa only [add_mul,map_add] using (show score B (f*pair^t*pathPoly j) +
      score B (g*pair^t*pathPoly j) ≤ _ from Nat.add_le_add hf hg)
  · intro l u e equiv bound terminal
    obtain rfl : n = j+(e+(l+((u+u)+(t+t)))) := by omega
    change score B (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j) ≤
      score A (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j)
    rw [← grid_sum,map_sum,map_sum]
    apply sum_le_sum
    intro v _
    apply rectangle B sep
    · omega
    all_goals
      rw [frozen_rank]
      dsimp only [lowerMiddleRank]
      have rv := rank_le v
      simp only [Nat.mul_one] at rv
      rcases terminal with fixed | full <;> omega

theorem binary_term {n s t j k l u e : ℕ} (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (dim : s+2*t+j=n)
    (width : j < k) (start : n=0 ∨ 0<t+j) (limit : n ≤ 2*k+2) :
    l+2*u+e=s → e ≤ k+2*j →
    score B (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j) ≤
      score (lowerResidueFinset n 3 k) (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j) := by
  exact binary_term_of_span B sep dim width (by omega)

private theorem short {n s t j k : ℕ} (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (dim : s+2*t+j=n)
    (width : j < k) (start : n=0 ∨ 0<t+j) (limit : n ≤ 2*k+2) :
    score B (middle^s*pair^t*pathPoly j) ≤
      score (lowerResidueFinset n 3 k) (middle^s*pair^t*pathPoly j) := by
  simpa [binaryPoly,homogeneous] using
    binary_term (l := s) (u := 0) (e := 0) B sep dim width start limit (by omega) (by omega)

/-- Every intermediate term of the four-letter expansion obeys the same comparison. -/
theorem four_term {n k : ℕ} (hk : 0 < k) (limit : n ≤ 2*k+2)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) (l s t j : ℕ)
    (dim : l+s+2*t+j=n) (width : j ≤ k) (started : s=0 ∨ 0<t+j) :
    score B (letters^l*middle^s*pair^t*pathPoly j) ≤
    score (lowerResidueFinset n 3 k) (letters^l*middle^s*pair^t*pathPoly j) := by
  let A := lowerResidueFinset n 3 k
  let P (f : Poly) := score B f ≤ score A f
  apply CappedTails.induction_from (n := n) (X 0) (X 1) (X 2) (X 3) hk P
  · intro f g hf hg
    change score B (f+g) ≤ score A (f+g)
    rw [map_add,map_add]
    exact Nat.add_le_add hf hg
  · intro l s t dim
    obtain rfl : n = k+(l+(s+(t+t))) := by omega
    change score B (letters^l*middle^s*pair^t*pathPoly k) ≤
      score A (letters^l*middle^s*pair^t*pathPoly k)
    rw [← cap_profile,map_sum,map_sum]
    apply sum_le_sum
    intro v _
    rw [map_sum,map_sum]
    apply sum_le_sum
    intro w _
    change _ ≤ score (lowerResidueFinset _ 3 k) _
    rw [← trunc_top]
    exact full_cell B sep (fun x _ ↦ le_top _ _ x) _
  · exact fun s t j eq width start ↦ short B sep eq width start limit
  · exact dim
  · exact width
  · exact started

/-- Exact unrestricted maximum on the first two diagonals above n=2k,
and every dimension below them. -/
theorem cardinality {n k : ℕ} (hk : 0 < k) (limit : n ≤ 2*k+2)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card := by
  let A := lowerResidueFinset n 3 k
  have all := four_term hk limit B sep n 0 0 0 (by omega) (by omega) (by omega)
  simp only [pow_zero,mul_one,show pathPoly 0 = 1 by rfl] at all
  change score B (letters^n) ≤ score A (letters^n) at all
  rw [← all_words,map_sum,map_sum] at all
  simp only [score_mon,Diagonal.sum_orbit] at all
  exact Nat.le_of_mul_le_mul_left all Fintype.card_pos

theorem extremal {n k : ℕ} (hk : 0 < k) (limit : n ≤ 2*k+2) :
    KSeparated (lowerResidueFinset n 3 k : Set (Word n)) k ∧
      ∀ B : Finset (Word n), KSeparated (B : Set (Word n)) k →
        B.card ≤ (lowerResidueFinset n 3 k).card := by
  refine ⟨?_,fun B sep ↦ cardinality hk limit B sep⟩
  intro x y hx hy
  exact lowerResidueFamily_kSeparated n 3 k (mem_lowerResidueFinset_iff.mp hx)
    (mem_lowerResidueFinset_iff.mp hy)

end
end WeightedChains.DThree.TwoDiagonals
