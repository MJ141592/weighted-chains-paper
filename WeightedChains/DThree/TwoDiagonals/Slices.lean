import WeightedChains.DThree.TwoDiagonals.Main

/-! Equality propagates to coordinate slices fixed at complementary digits. -/

namespace WeightedChains.DThree.TwoDiagonals
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial
open WeightedChains.SupportBands WeightedChains.DThree.Truncated Finset
noncomputable section

theorem padded_profile (k l s t e : ℕ) :
    (∑ w : Word l, ∑ v : Cube s 1, ∑ h ∈ range (e+1),
      pathPoly k*mon (Fin.append (binaryPath e h) (Fin.append w (Fin.append (middleWord v) (paired t))))) =
      binaryPoly e*(letters^l*middle^s*pair^t*pathPoly k) := by
  simp only [mon_append,paired_mon,← mul_sum,← sum_mul,binary_profile,middle_words,all_words]
  ring

/-- Hold a centered binary path of width two in reserve while expanding the
other coordinates. It can enter the second capped expansion at width two. -/
private theorem padded {m k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (lim : m+2 ≤ 2*k+2)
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

theorem path_one : pathPoly 1 = letters := by
  simp [pathPoly,basic,homogeneous,letters]; ring

theorem split_two : letters^2 = pathPoly 2 + middle*letters + pair := by
  have h := four_letter_split (X 0) (X 1) (X 2) (X 3) 0
  change letters*pathPoly 1 = pathPoly 2+middle*pathPoly 1+pair*pathPoly 0 at h
  simpa only [path_one,show pathPoly 0=1 by rfl,mul_one,pow_two] using h

theorem full_score {n : ℕ} (B : Finset (Word n)) :
    score B (letters^n) = Fintype.card (Equiv.Perm (Fin n))*B.card := by
  rw [← all_words,map_sum]; simp only [score_mon,Diagonal.sum_orbit]

/-- A labelled coordinate slice with the two indicated final digits, after permutation. -/
def fibre {m : ℕ} (B : Finset (Word (m+2))) (p : Diagonal.Perm (m+2)) (z : Word 2) :
    Finset (Word m) := univ.filter fun u ↦ Diagonal.rotate p (Fin.append u z) ∈ B

theorem fibre_separated {m k : ℕ} (B : Finset (Word (m+2)))
    (sep : KSeparated (B : Set (Word (m+2))) k) (p : Diagonal.Perm (m+2)) (z : Word 2) :
    KSeparated (fibre B p z : Set (Word m)) k := by
  intro x y hx hy hxy ne
  have h := sep (mem_filter.mp hx).2 (mem_filter.mp hy).2 (fun i ↦ join_le hxy le_rfl (p i)) (by
    intro eq
    apply ne
    have e := (Diagonal.rotate p).injective eq
    funext i
    simpa using congrFun e (Fin.castAdd 2 i))
  simpa only [Diagonal.rotate_distance,dist_join,Eventual.dist_self,add_zero] using h

theorem fibre_lower {m k : ℕ} (p : Diagonal.Perm (m+2)) (z : Word 2) (hr : rank z=3) :
    fibre (lowerResidueFinset (m+2) 3 k) p z = lowerResidueFinset m 3 k := by
  ext w
  simp only [fibre,lowerResidueFinset,mem_filter,mem_univ,true_and]
  have rot : rank (Diagonal.rotate p (Fin.append w z)) = rank (Fin.append w z) :=
    Equiv.sum_comp p (fun i ↦ ((Fin.append w z) i).val)
  rw [rot,rank_join,hr,show lowerMiddleRank (m+2) 3 = lowerMiddleRank m 3+3 by
    dsimp [lowerMiddleRank]; omega]
  exact ⟨Nat.ModEq.add_right_cancel' 3,fun h ↦ h.add_right 3⟩

theorem fibre_score {m : ℕ} (B : Finset (Word (m+2))) (z : Word 2) :
    score B (mon z*letters^m) = ∑ p : Diagonal.Perm (m+2), (fibre B p z).card := by
  rw [mul_comm,← all_words,sum_mul,map_sum]
  simp_rw [← mon_append,score_mon,Diagonal.orbitSum]
  rw [sum_comm]
  simp only [fibre,card_filter,Diagonal.marks]

theorem fibre_bound {m k : ℕ} (hk : 0 < k) (lim : m ≤ 2*k+2) (B : Finset (Word (m+2)))
    (sep : KSeparated (B : Set (Word (m+2))) k) (z : Word 2) (hr : rank z=3) :
    score B (mon z*letters^m) ≤ score (lowerResidueFinset (m+2) 3 k) (mon z*letters^m) := by
  rw [fibre_score,fibre_score]
  apply sum_le_sum
  intro p _
  rw [fibre_lower p z hr]
  exact cardinality hk lim _ (fibre_separated B sep p z)

/-- Every maximizing family ties the central residue separately on
the two averaged slices fixing digits 0,3 and 1,2. -/
theorem pair_scores {m k : ℕ} (hk : 2 ≤ k) (lim : m+3 ≤ 2*k+2)
    (B : Finset (Word (m+3))) (sep : KSeparated (B : Set (Word (m+3))) k)
    (eq : B.card = (lowerResidueFinset (m+3) 3 k).card) :
    let A := lowerResidueFinset (m+3) 3 k
    score B (pair*letters^(m+1)) = score A (pair*letters^(m+1)) ∧
    score B ((X 1*X 2)*letters^(m+1)) = score A ((X 1*X 2)*letters^(m+1)) := by
  let A := lowerResidueFinset (m+3) 3 k
  change score B (pair*letters^(m+1)) = score A (pair*letters^(m+1)) ∧ _
  let Q (f : Poly) := score B f ≤ score A f
  have q (l s t j : ℕ) (dim : l+s+2*t+j=m+3) (width : j≤k) (start : s=0 ∨ 0<t+j) :
      Q (letters^l*middle^s*pair^t*pathPoly j) := four_term (by omega) lim B sep l s t j dim width start
  have whole : score B (letters^(m+3)) = score A (letters^(m+3)) := by rw [full_score,full_score,eq]
  have h1 := q (m+1) 0 0 2 (by omega) hk (by omega)
  have h2 := q (m+1) 1 0 1 (by omega) (by omega) (by omega)
  have h3 := q (m+1) 0 1 0 (by omega) (by omega) (by omega)
  dsimp only [Q] at h1 h2 h3
  simp only [pow_zero,pow_one,mul_one,path_one,show pathPoly 0=1 by rfl] at h1 h2 h3
  have spl : letters^(m+3) =
      letters^(m+1)*pathPoly 2 + letters^(m+1)*middle*letters + letters^(m+1)*pair := by
    calc _ = letters^(m+1)*letters^2 := by rw [← pow_add]
         _ = _ := by rw [split_two]; ring
  rw [spl,map_add,map_add,map_add,map_add] at whole
  have hmid : score B (letters^(m+1)*middle*letters) =
      score A (letters^(m+1)*middle*letters) := by omega
  refine ⟨by rw [mul_comm pair]; omega,?_⟩
  have h4 := q m 1 0 2 (by omega) hk (by omega)
  have h5 := q m 2 0 1 (by omega) (by omega) (by omega)
  have h6 := q m 1 1 0 (by omega) (by omega) (by omega)
  dsimp only [Q] at h4 h5 h6
  simp only [pow_zero,pow_one,mul_one,path_one,show pathPoly 0=1 by rfl] at h4 h5 h6
  have spl' : letters^(m+1)*middle*letters =
      letters^m*middle*pathPoly 2 + letters^m*middle^2*letters + letters^m*middle*pair := by
    calc _ = letters^m*middle*letters^2 := by rw [pow_succ]; ring
         _ = _ := by rw [split_two]; ring
  rw [spl',map_add,map_add,map_add,map_add] at hmid
  have hmid' : score B (letters^m*middle^2*letters) = score A (letters^m*middle^2*letters) := by omega
  have h7 := padded (m := m+1) hk (by omega) lim B sep
  have shift : letters^m*middle^2*letters =
      binaryPoly 2*letters^(m+1)+(X 1*X 2)*letters^(m+1) := by
    change letters^m*(X 1+X 2)^2*letters =
      homogeneous (X 1) (X 2) 2*letters^(m+1)+(X 1*X 2)*letters^(m+1)
    simp [homogeneous,pow_succ]; ring
  rw [shift,map_add,map_add] at hmid'
  change score B (binaryPoly 2*letters^(m+1)) ≤ score A (binaryPoly 2*letters^(m+1)) at h7
  have h8 := fibre_bound (by omega : 0 < k) (m := m+1) (by omega) B sep (middlePair 1)
    (by simp [middlePair_rank])
  simp only [middlePair_mon,pow_one] at h8
  change score B ((X 1*X 2)*letters^(m+1)) ≤ score A ((X 1*X 2)*letters^(m+1)) at h8
  change score B ((X 1*X 2)*letters^(m+1)) = score A ((X 1*X 2)*letters^(m+1))
  omega


/-- Every individual slice with a complementary pair of fixed digits has
maximum cardinality in two fewer dimensions. -/
theorem fibre_equality {m k : ℕ} (hk : 2 ≤ k) (lim : m+3 ≤ 2*k+2)
    (B : Finset (Word (m+3))) (sep : KSeparated (B : Set (Word (m+3))) k)
    (eq : B.card = (lowerResidueFinset (m+3) 3 k).card)
    (p : Diagonal.Perm (m+3)) (z : Word 2) (hr : rank z=3) :
    (fibre B p z).card = (lowerResidueFinset (m+1) 3 k).card := by
  let A := lowerResidueFinset (m+3) 3 k
  have mono := pair_scores hk lim B sep eq
  have kinds : mon z = pair ∨ mon z = X 1*X 2 := by
    have e : (z 0).val+(z 1).val=3 := by simpa [rank,Fin.sum_univ_two] using hr
    rw [mon,Fin.prod_univ_two]
    generalize ha : z 0 = a at *
    generalize hb : z 1 = b at *
    fin_cases a <;> fin_cases b <;> norm_num at e <;> simp [pair,mul_comm]
  have equal : score B (mon z*letters^(m+1)) = score A (mon z*letters^(m+1)) := by
    rcases kinds with h | h
    · rw [h]; exact mono.1
    · rw [h]; exact mono.2
  rw [fibre_score,fibre_score] at equal
  have bound (q : Diagonal.Perm (m+3)) :
      (fibre B q z).card ≤ (fibre A q z).card := by
    rw [fibre_lower q z hr]
    exact cardinality (by omega) (by omega) _ (fibre_separated B sep q z)
  have eqp := (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ bound q)).mp equal p (mem_univ _)
  rwa [fibre_lower p z hr] at eqp

end
end WeightedChains.DThree.TwoDiagonals
