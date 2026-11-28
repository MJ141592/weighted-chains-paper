import WeightedChains.ResidueSymmetry

/-!
# A counterexample to the unrestricted alphabet conjecture

For `k ≥ 2` in dimension `n = 2 * k + 1`, write `t = d / 2`. The lower central rank is
`d * k + t`. For positive `t`, the first rank of its residue class is
`t - 1`. Replace this layer by the rank-`t` vertices with at most one zero.
Gaining `d * k` in at most `k` coordinates would require `k` zero coordinates
at the start. Thus the replacement preserves separation when `1 < k`.

Stars and bars counts the first two layers. A union bound over pairs of zero
coordinates shows that the replacement increases the size once
`t + n - 2 > n.choose 2 * (n - 2)`.
-/

namespace WeightedChains.Counterexample

open WeightedChains.Cube Finset

/-- The rank-`r` points supported on `s`. -/
private def faceLayer {n : ℕ} (d r : ℕ) (s : Finset (Fin n)) : Finset (Cube n d) :=
  univ.filter fun x ↦ rank x = r ∧ ∀ i ∉ s, x i = 0

private theorem mem_faceLayer {n d r : ℕ} {s : Finset (Fin n)} {x : Cube n d} :
    x ∈ faceLayer d r s ↔ rank x = r ∧ ∀ i ∉ s, x i = 0 := by
  simp [faceLayer]

private theorem mem_fullLayer {n d r : ℕ} {x : Cube n d} :
    x ∈ faceLayer d r univ ↔ rank x = r := by
  simp [mem_faceLayer]

/-- Below rank `d + 1`, the cap on the digits is automatic, even on a face. -/
private theorem card_faceLayer {n d r : ℕ} (s : Finset (Fin n)) (hr : r ≤ d) :
    (faceLayer d r s).card = (s.card + r - 1).choose r := by
  classical
  rw [← Finset.card_finsuppAntidiag_nat_eq_choose (s := s)]
  let digits (x : Cube n d) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (x i).val
  apply Finset.card_bij (fun x _ ↦ digits x)
  · intro x hx
    obtain ⟨hrank, hzero⟩ := mem_faceLayer.mp hx
    apply Finset.mem_finsuppAntidiag.mpr
    constructor
    · calc
        ∑ i ∈ s, digits x i = ∑ i, digits x i := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          change (x i).val = 0
          rw [hzero i hi]
          rfl
        _ = r := hrank
    · intro i hi
      contrapose! hi
      rw [Finsupp.mem_support_iff, not_not]
      change (x i).val = 0
      rw [hzero i hi]
      rfl
  · intro x _ y _ heq
    funext i
    exact Fin.ext (DFunLike.congr_fun heq i)
  · intro f hf
    obtain ⟨hsum, hsupp⟩ := Finset.mem_finsuppAntidiag.mp hf
    have hzero {i} (hi : i ∉ s) : f i = 0 :=
      Finsupp.notMem_support_iff.mp (fun h ↦ hi (hsupp h))
    have htotal : ∑ i, f i = r := by
      rw [← hsum]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hzero hi)).symm
    let x : Cube n d := fun i ↦ ⟨f i, by
      have hle : f i ≤ ∑ j, f j := Finset.single_le_sum (f := fun j ↦ f j)
        (fun j _ ↦ Nat.zero_le (f j)) (Finset.mem_univ i)
      omega⟩
    refine ⟨x, mem_faceLayer.mpr ⟨htotal, fun i hi ↦ Fin.ext (hzero hi)⟩, ?_⟩
    ext i
    rfl

private def zeros {n d : ℕ} (x : Cube n d) : Finset (Fin n) :=
  univ.filter fun i ↦ x i = 0

private def shiftedLayer (n d t : ℕ) : Finset (Cube n d) :=
  (faceLayer d t univ).filter fun x ↦ (zeros x).card < 2

private theorem mem_shiftedLayer {n d t : ℕ} {x : Cube n d} :
    x ∈ shiftedLayer n d t ↔ rank x = t ∧ (zeros x).card < 2 := by
  simp [shiftedLayer, mem_fullLayer]

/-- A shift of maximal rank span forces every changed coordinate to start at zero. -/
private theorem full_span_requires_zeros {n d k : ℕ} {x y : Cube n d}
    (hd : 0 < d) (hxy : x ≤ y) (hwidth : hammingDistance x y ≤ k)
    (hspan : d * k ≤ rank y - rank x) : k ≤ (zeros x).card := by
  have hbound := rank_sub_le_hammingDistance_mul x y hxy
  have hk : hammingDistance x y = k := by
    rw [Nat.mul_comm d k] at hspan
    exact le_antisymm hwidth ((Nat.mul_le_mul_right_iff hd).mp (hspan.trans hbound))
  rw [← hk]
  apply Finset.card_le_card
  intro i hi
  simp only [zeros, mem_filter, mem_univ, true_and]
  by_contra hn
  have hdiff : x i ≠ y i := (Finset.mem_filter.mp hi).2
  have hlt : ∑ j, ((y j).val - (x j).val) <
      ∑ j, (if x j ≠ y j then d else 0) := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : x j = y j
      · simp [hj]
      · simp only [hj, if_true, ne_eq, not_false_eq_true]
        exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (y j).isLt)
    · refine ⟨i, mem_univ _, ?_⟩
      rw [if_pos hdiff]
      have hx : (x i).val ≠ 0 := fun h ↦ hn (Fin.ext h)
      have hy := (y i).isLt
      omega
  rw [Finset.sum_tsub_distrib _ (fun j _ ↦ show (x j).val ≤ (y j).val from hxy j)] at hlt
  change rank y - rank x < _ at hlt
  have hsum : (∑ j, if x j ≠ y j then d else 0) = hammingDistance x y * d := by
    simp [hammingDistance, differingCoordinates, Finset.sum_ite]
  rw [hsum, hk, Nat.mul_comm k d] at hlt
  exact hlt.not_ge hspan

/-- The first layer removed and the inward shift inserted in its place. -/
def shiftedFamily (n d k : ℕ) : Finset (Cube n d) :=
  (lowerResidueFinset n d k \ faceLayer d (d / 2 - 1) univ) ∪ shiftedLayer n d (d / 2)

private theorem middle_rank {n d k : ℕ} (hn : n = 2 * k + 1) :
    lowerMiddleRank n d = (d / 2) + d * k := by
  rw [lowerMiddleRank, hn, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * k) d]
  rw [show d * (2 * k) = d * k * 2 by ring]
  omega

private theorem rank_of_retained {n d k : ℕ} {x : Cube n d} (hn : n = 2 * k + 1)
    (hk : 1 < k) (ht : 0 < d / 2)
    (hx : x ∈ lowerResidueFinset n d k \ faceLayer d (d / 2 - 1) univ) :
    d / 2 + d * k ≤ rank x := by
  obtain ⟨hmod, hne⟩ := Finset.mem_sdiff.mp hx
  have hm : rank x ≡ lowerMiddleRank n d [MOD d * k + 1] :=
    mem_lowerResidueFinset_iff.mp hmod
  rw [middle_rank hn, show d / 2 + d * k = (d / 2 - 1) + (d * k + 1) by omega,
    Nat.modEq_add_modulus_iff] at hm
  have hlt : d / 2 - 1 < d * k + 1 := by
    have : d ≤ d * k := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hle : d / 2 - 1 ≤ rank x := by
    rw [← Nat.mod_eq_of_lt hlt, ← hm]
    exact Nat.mod_le _ _
  have hne' : rank x ≠ d / 2 - 1 := fun h ↦ hne (mem_fullLayer.mpr h)
  have := hm.symm.add_le_of_lt (lt_of_le_of_ne hle (Ne.symm hne'))
  omega

theorem shiftedFamily_kSeparated {n d k : ℕ} (hn : n = 2 * k + 1)
    (hk : 1 < k) (ht : 0 < d / 2) :
    KSeparated (shiftedFamily n d k : Set (Cube n d)) k := by
  intro x y hx hy hxy hne
  have hlt := rank_strictMono hxy hne
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact lowerResidueFamily_kSeparated n d k
      (mem_lowerResidueFinset_iff.mp (mem_sdiff.mp hx).1)
      (mem_lowerResidueFinset_iff.mp (mem_sdiff.mp hy).1) hxy hne
  · have := rank_of_retained hn hk ht hx
    have := (mem_shiftedLayer.mp hy).1
    omega
  · obtain ⟨hr, hz⟩ := mem_shiftedLayer.mp hx
    have hret := rank_of_retained hn hk ht hy
    by_contra! hwidth
    have := full_span_requires_zeros (by omega) hxy hwidth (by omega)
    omega
  · have := (mem_shiftedLayer.mp hx).1
    have := (mem_shiftedLayer.mp hy).1
    omega

/-- The omitted points belong to the union of the codimension-two faces. -/
private theorem card_omitted_le (n d t : ℕ) (ht : t ≤ d) :
    (faceLayer d t univ \ shiftedLayer n d t).card ≤
      n.choose 2 * (n - 2 + t - 1).choose t := by
  classical
  let pairs := (univ : Finset (Fin n)).powersetCard 2
  calc
    _ ≤ (pairs.biUnion (fun s ↦ faceLayer d t sᶜ)).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hin, hout⟩ := mem_sdiff.mp hx
      have hr := mem_fullLayer.mp hin
      have hz : 2 ≤ (zeros x).card := by
        by_contra! h
        exact hout (mem_shiftedLayer.mpr ⟨hr, h⟩)
      obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hz
      refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
        mem_faceLayer.mpr ⟨hr, ?_⟩⟩
      intro i hi
      exact (mem_filter.mp (hs (by simpa using hi))).2
    _ ≤ ∑ s ∈ pairs, (faceLayer d t sᶜ).card := Finset.card_biUnion_le
    _ = ∑ _s ∈ pairs, (n - 2 + t - 1).choose t := by
      apply sum_congr rfl
      intro s hs
      rw [card_faceLayer _ ht, Finset.card_compl, Fintype.card_fin,
        (mem_powersetCard.mp hs).2]
    _ = _ := by simp [pairs]

/-- If the increase in layer size pays for all the omitted points and leaves
`g` over, the new family gains at least `g` over the proposed maximum. -/
private theorem gain_of_count {n d k g : ℕ} (hn : n = 2 * k + 1)
    (hk : 1 < k) (ht : 0 < d / 2)
    (hcount : (n + (d / 2 - 1) - 1).choose (d / 2 - 1) +
        n.choose 2 * (n - 2 + d / 2 - 1).choose (d / 2) + g ≤
          (n + d / 2 - 1).choose (d / 2)) :
    (lowerResidueFinset n d k).card + g ≤ (shiftedFamily n d k).card := by
  let old := faceLayer (n := n) d (d / 2 - 1) univ
  let full := faceLayer (n := n) d (d / 2) univ
  let kept := lowerResidueFinset n d k \ old
  have hdis : Disjoint kept (shiftedLayer n d (d / 2)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := rank_of_retained hn hk ht hx
    have := (mem_shiftedLayer.mp hy).1
    have := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < k)
    omega
  change _ ≤ (kept ∪ shiftedLayer n d (d / 2)).card
  rw [Finset.card_union_of_disjoint hdis]
  have hA : (lowerResidueFinset n d k).card ≤ kept.card + old.card :=
    Finset.card_le_card_sdiff_add_card
  have hB : full.card ≤ (full \ shiftedLayer n d (d / 2)).card +
      (shiftedLayer n d (d / 2)).card := Finset.card_le_card_sdiff_add_card
  have homit := card_omitted_le n d (d / 2) (by omega)
  change (full \ _).card ≤ _ at homit
  have hold : old.card = (n + (d / 2 - 1) - 1).choose (d / 2 - 1) := by
    simpa [old] using card_faceLayer (n := n) univ (by omega : d / 2 - 1 ≤ d)
  have hfull : full.card = (n + d / 2 - 1).choose (d / 2) := by
    simpa [full] using card_faceLayer (n := n) univ (by omega : d / 2 ≤ d)
  omega

/-- Pascal's identity compares the growth of the full layer with the size of
a single codimension-two face. Here `n = p + 3` and `t = s + 1`. -/
private theorem layer_growth (p s b : ℕ) (h : b * (p + 1) < p + s + 2) :
    (p + s + 2).choose s + b * (p + s + 1).choose (s + 1) <
      (p + s + 3).choose (s + 1) := by
  rw [Nat.choose_succ_succ' (p + s + 2) s]
  apply Nat.add_lt_add_left
  have hpos : 0 < (p + s + 1).choose (s + 1) := Nat.choose_pos (by omega)
  have hrat := Nat.choose_mul_succ_eq (p + s + 1) (s + 1)
  rw [show p + s + 1 + 1 - (s + 1) = p + 1 by omega] at hrat
  apply (Nat.mul_lt_mul_right (by omega : 0 < p + 1)).mp
  calc
    _ = b * (p + 1) * (p + s + 1).choose (s + 1) := by ac_rfl
    _ < (p + s + 2) * (p + s + 1).choose (s + 1) := Nat.mul_lt_mul_of_pos_right h hpos
    _ = _ := (Nat.mul_comm _ _).trans hrat

/-- For each separation parameter `k ≥ 2`, at the first dimension past
Appendix B the proposed families are beaten for all sufficiently large `d`.
The displayed threshold is a sufficient bound. -/
theorem shiftedFamily_larger {n d k : ℕ} (hn : n = 2 * k + 1) (hk : 1 < k)
    (ht : 0 < d / 2) (hsize : n.choose 2 * (n - 2) < d / 2 + n - 2) :
    (lowerResidueFinset n d k).card < (shiftedFamily n d k).card := by
  apply gain_of_count (g := 1) hn hk ht
  obtain ⟨p, hp⟩ : ∃ p, n = p + 3 := ⟨n - 3, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, d / 2 = s + 1 := ⟨d / 2 - 1, by omega⟩
  have h := layer_growth p s (n.choose 2) (by
    rwa [show p + 1 = n - 2 by omega, show p + s + 2 = d / 2 + n - 2 by omega])
  rwa [show d / 2 - 1 = s by omega, show n + s - 1 = p + s + 2 by omega,
    show n - 2 + d / 2 - 1 = p + s + 1 by omega, show n + d / 2 - 1 = p + s + 3 by omega,
    hs]

/-- An equal-sided counterexample, with a certified lower bound on the gain
over both central residue families. -/
theorem counterexample_5_56_2 :
    ∃ B : Finset (Cube 5 56), KSeparated (B : Set (Cube 5 56)) 2 ∧
      (lowerResidueFinset 5 56 2).card + 145 ≤ B.card ∧
      (upperResidueFinset 5 56 2).card + 145 ≤ B.card := by
  refine ⟨shiftedFamily 5 56 2, shiftedFamily_kSeparated (by norm_num) (by norm_num)
    (by norm_num), ?_⟩
  rw [← card_lowerResidueFinset_eq_card_upperResidueFinset]
  have h := gain_of_count (n := 5) (d := 56) (k := 2) (g := 145)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.choose])
  exact ⟨h, h⟩

/-- Negation of the cardinality part of the proposed extension to `d > 2`. -/
theorem not_general_cardinality_bound :
    ¬ ∀ (n k d : ℕ), 1 < k → k ≤ n → 2 < d →
      ∀ B : Finset (Cube n d), KSeparated (B : Set (Cube n d)) k →
        B.card ≤ (lowerResidueFinset n d k).card := by
  intro h
  obtain ⟨B, hsep, hgain, _⟩ := counterexample_5_56_2
  have := h 5 2 56 (by norm_num) (by norm_num) (by norm_num) B hsep
  omega

end WeightedChains.Counterexample
