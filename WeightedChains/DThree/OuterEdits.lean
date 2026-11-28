import WeightedChains.DThree.MiddleRigidity

/-!
# Editing both outer tails in the first dimension beyond the large-k bound

A word near an end of the cube that conflicts with the middle layer
forces a distinct omission for every choice of `k` of its zero coordinates,
after reflection at the upper end. Compare this with the number of words
available in the two tails.
-/

namespace WeightedChains.DThree

open WeightedChains.Cube Finset

/-- At any accessible rank from `rank x + k` through `rank x + 3k`, each
choice of `k` zeros of a retained word forces a distinct missing word. -/
theorem missing_layer_lower_bound {n k c : ℕ} (B : Finset (Cube n 3))
    (hk : 0 < k) (hsep : KSeparated (B : Set (Cube n 3)) k) {x : Cube n 3} (hx : x ∈ B)
    (hl : rank x + k ≤ c) (hu : c ≤ rank x + 3 * k) :
    (typeOf x 0).choose k ≤ (rankLayer n c \ B).card := by
  let Z := univ.filter (fun i ↦ x i = 0)
  have sub : Z.powersetCard k ⊆ (rankLayer n c \ B).image (differingCoordinates x) := by
    intro I hI
    obtain ⟨hIz, hcard⟩ := mem_powersetCard.mp hI
    let paint := fun (v : Fin 4) (i : Fin n) ↦ if i ∈ I then v else x i
    have zero (i) (hi : i ∈ I) : x i = 0 := (mem_filter.mp (hIz hi)).2
    have digit (v : Fin 4) (i) : (paint v i).val = (x i).val + if i ∈ I then v.val else 0 := by
      by_cases hi : i ∈ I
      · simp [paint, hi, zero i hi]
      · simp [paint, hi]
    have ranks (v : Fin 4) : rank (paint v) = rank x + k * v.val := by
      simp [rank, digit, sum_add_distrib, hcard]
    have hlow : x ≤ paint 1 := by
      intro i
      by_cases hi : i ∈ I
      · simp [paint, hi, zero i hi]
      · simp [paint, hi]
    have hle : paint 1 ≤ paint 3 := by
      intro i
      by_cases hi : i ∈ I <;> simp [paint, hi]
    have rlow : rank (paint 1) = rank x + k := by simpa using ranks 1
    have rhigh : rank (paint 3) = rank x + 3 * k := by simpa [Nat.mul_comm] using ranks 3
    obtain ⟨y, hly, hyu, hr⟩ := exists_at_offset hle (c - rank (paint 1)) (by omega)
    have hyc : rank y = c := by omega
    have hcoord : differingCoordinates x y = I := by
      ext i
      by_cases hi : i ∈ I
      · have hpos : (1 : Fin 4) ≤ y i := by simpa [paint, hi] using hly i
        have hne : x i ≠ y i := by
          rw [zero i hi]
          intro he
          rw [← he] at hpos
          exact (by norm_num : ¬ (1 : Fin 4) ≤ 0) hpos
        simp [differingCoordinates, hi, hne]
      · have hback : y i ≤ x i := by simpa [paint, hi] using hyu i
        have he := le_antisymm ((hlow.trans hly) i) hback
        simp [differingCoordinates, hi, he]
    refine mem_image.mpr ⟨y, mem_sdiff.mpr ⟨mem_rankLayer.mpr hyc, fun hy ↦ ?_⟩, hcoord⟩
    have hne : x ≠ y := fun he ↦ by rw [he] at hl; omega
    have hd := hsep hx hy (hlow.trans hly) hne
    simp [hammingDistance, hcoord, hcard] at hd
  have he := (card_le_card sub).trans card_image_le
  simpa [typeOf, Z, card_powersetCard] using he

private def tail (n t : ℕ) : Finset (Cube n 3) := univ.filter (fun x ↦ rank x ≤ t)

private theorem tail_card (n t : ℕ) : (tail n t).card ≤ (n + t).choose t := by
  classical
  let all := (univ : Finset (Option (Fin n))).finsuppAntidiag t
  let counts (x : Cube n 3) : Option (Fin n) →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i ↦ i.elim (t - rank x) (fun j ↦ (x j).val))
  have hc : (tail n t).card ≤ all.card := by
    apply card_le_card_of_injOn counts
    · intro x hx
      apply mem_finsuppAntidiag.mpr
      refine ⟨?_, subset_univ _⟩
      have hr := (mem_filter.mp hx).2
      rw [Fintype.sum_option]
      change t - rank x + rank x = t
      omega
    · intro x _ y _ he
      funext i
      exact Fin.ext (DFunLike.congr_fun he (some i))
  simpa [all, card_finsuppAntidiag_nat_eq_choose, Nat.add_right_comm] using hc

private theorem mirrored_holes {n c : ℕ} (B : Finset (Cube n 3)) (hc : c ≤ 3 * n) :
    (rankLayer n (3 * n - c) \ reflectFinset B).card = (rankLayer n c \ B).card := by
  rw [← card_reflectFinset (rankLayer n c \ B)]
  apply congrArg card
  ext x
  simp only [mem_sdiff, mem_rankLayer, mem_reflectFinset_iff, rank_reflect]
  have := rank_le x
  exact and_congr (by omega) Iff.rfl

/-- At `n = 2k+1`, permit arbitrary deletions, including in the middle, and
insertions from both outer tails of depth `t`. The binomial inequality makes
every nontrivial such exchange with the lower candidate strictly lose. -/
theorem two_tail_exchange_strict_loss {n k t : ℕ} (hn : n = 2 * k + 1) (hk : 1 < k)
    (ht : t ≤ k) (hcount : 2 * (n + t).choose t < (n - t).choose k)
    (B : Finset (Cube n 3)) (hsep : KSeparated (B : Set (Cube n 3)) k)
    (hout : ∀ x ∈ B \ lowerResidueFinset n 3 k, rank x ≤ t ∨ 3 * n - t ≤ rank x)
    (hdiff : B ≠ lowerResidueFinset n 3 k) : B.card < (lowerResidueFinset n 3 k).card := by
  let A := lowerResidueFinset n 3 k
  let c := 3 * k + 1
  have mid : lowerMiddleRank n 3 = c := by unfold lowerMiddleRank c; omega
  have hca : ∀ {x : Cube n 3}, rank x = c → x ∈ A := by
    intro x hx
    apply mem_filter.mpr
    exact ⟨mem_univ _, by rw [hx, mid]⟩
  have hAsep : KSeparated (A : Set (Cube n 3)) k :=
    fun hx hy ↦ lowerResidueFamily_kSeparated n 3 k (mem_lowerResidueFinset_iff.mp hx)
      (mem_lowerResidueFinset_iff.mp hy)
  by_contra! hlarge
  change A.card ≤ B.card at hlarge
  have sub : B \ A ⊆ tail n t ∪ reflectFinset (tail n t) := by
    intro x hx
    rcases hout x hx with hl | hu
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hl⟩)
    · apply mem_union_right
      apply mem_reflectFinset_iff.mpr
      exact mem_filter.mpr ⟨mem_univ _, by rw [rank_reflect]; omega⟩
  have hnew := (card_le_card sub).trans (card_union_le _ _)
  rw [card_reflectFinset] at hnew
  have htcard := tail_card n t
  have hholes : (rankLayer n c \ B).card < (n - t).choose k := by
    have hsub : rankLayer n c \ B ⊆ A \ B := by
      intro x hx
      exact mem_sdiff.mpr ⟨hca (mem_rankLayer.mp (mem_sdiff.mp hx).1), (mem_sdiff.mp hx).2⟩
    have hs := card_le_card hsub
    have ha := card_sdiff_add_card_inter A B
    have hb := card_sdiff_add_card_inter B A
    rw [inter_comm] at hb
    omega
  have far {D : Finset (Cube n 3)} {z y : Cube n 3} (s : ℕ) (hz : z ∈ D)
      (hD : KSeparated (D : Set (Cube n 3)) k) (hsmall : rank z ≤ t)
      (hy : rank y = s) (hzy : z ≤ y) (hgap : rank z + k ≤ s)
      (hfew : (rankLayer n s \ D).card < (n - t).choose k) : k < hammingDistance z y := by
    by_contra! hd
    have hg := rank_sub_le_hammingDistance_mul z y hzy
    have hmiss := missing_layer_lower_bound D (by omega : 0 < k) hD hz hgap (by omega)
    have hnz := dimension_le_rank_add_zeros z
    have hch := Nat.choose_le_choose k (by omega : n - t ≤ typeOf z 0)
    omega
  let F := B ∪ rankLayer n c
  have hF : KSeparated (F : Set (Cube n 3)) k := by
    intro x y hx hy hxy hne
    have hr := rank_strictMono hxy hne
    rcases mem_union.mp hx with hxb | hxl <;> rcases mem_union.mp hy with hyb | hyl
    · exact hsep hxb hyb hxy hne
    · have hyr := mem_rankLayer.mp hyl
      by_cases hxa : x ∈ A
      · exact hAsep hxa (hca hyr) hxy hne
      · have hh := hout x (mem_sdiff.mpr ⟨hxb, hxa⟩)
        apply far c hxb hsep (by unfold c at hyr; omega) hyr hxy _ hholes
        unfold c at hyr ⊢
        omega
    · have hxr := mem_rankLayer.mp hxl
      by_cases hya : y ∈ A
      · exact hAsep (hca hxr) hya hxy hne
      · have hh := hout y (mem_sdiff.mpr ⟨hyb, hya⟩)
        have hy' : reflect y ∈ reflectFinset B := by simpa using hyb
        have hx' : rank (reflect x) = 3 * n - c := by rw [rank_reflect, hxr]; omega
        have hh' : rank (reflect y) ≤ t := by rw [rank_reflect]; unfold c at hxr; omega
        have hfar := far (3 * n - c) hy' (kSeparated_reflectFinset hsep) hh' hx'
          (reflect_anti hxy) (by unfold c; omega)
          (by rwa [mirrored_holes B (by unfold c; omega)])
        simpa [hammingDistance_comm (x := y) (y := x)] using hfar
    · have := mem_rankLayer.mp hxl
      have := mem_rankLayer.mp hyl
      omega
  have hh := full_middle_rigidity F (by omega) (by omega) (c := c)
    (by unfold c; omega) (by unfold c; omega) (fun x hx ↦ mem_union_right _ (mem_rankLayer.mpr hx)) hF
  have hA : univ.filter (fun x : Cube n 3 ↦ rank x ≡ c [MOD 3 * k + 1]) = A := by
    simp only [A, lowerResidueFinset, mid]
  dsimp only at hh
  rw [hA] at hh
  have hsub : B ⊆ F := subset_union_left
  have hc := card_le_card hsub
  have hFeq := hh.2 (le_antisymm hh.1 (hlarge.trans hc))
  rw [hFeq] at hsub
  exact hdiff (eq_of_subset_of_card_le hsub hlarge)

/-- Reflection transports the two-tail obstruction to the upper candidate. -/
theorem two_tail_upper_exchange_strict_loss {n k t : ℕ} (hn : n = 2 * k + 1) (hk : 1 < k)
    (ht : t ≤ k) (hcount : 2 * (n + t).choose t < (n - t).choose k)
    (B : Finset (Cube n 3)) (hsep : KSeparated (B : Set (Cube n 3)) k)
    (hout : ∀ x ∈ B \ upperResidueFinset n 3 k, rank x ≤ t ∨ 3 * n - t ≤ rank x)
    (hdiff : B ≠ upperResidueFinset n 3 k) : B.card < (upperResidueFinset n 3 k).card := by
  rw [← reflectFinset_lowerResidueFinset, card_reflectFinset, ← card_reflectFinset B]
  apply two_tail_exchange_strict_loss hn hk ht hcount (reflectFinset B) (kSeparated_reflectFinset hsep)
  · intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    have hh := hout (reflect x) (mem_sdiff.mpr
      ⟨mem_reflectFinset_iff.mp hx, fun h ↦ hn ((reflect_mem_upperResidueFinset_iff x).mp h)⟩)
    rw [rank_reflect] at hh
    have := rank_le x
    omega
  · intro he
    apply hdiff
    simpa only [reflectFinset_reflectFinset, reflectFinset_lowerResidueFinset] using
      congrArg reflectFinset he

/-- Both tails may have depth one fifth of the separation parameter along
the infinite sequence `k = 5t`. -/
theorem two_tail_fifth_count {t : ℕ} (ht : 0 < t) :
    2 * (10 * t + 1 + t).choose t < (10 * t + 1 - t).choose (5 * t) := by
  have blocks (j : ℕ) : 126 ^ j ≤ (9 * j).choose (5 * j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Nat.mul_succ, Nat.add_choose_eq, pow_succ]
      have hmem : (5 * j, 5) ∈ antidiagonal (5 * j + 5) := by simp
      have hh := single_le_sum (f := fun p : ℕ × ℕ ↦ (9 * j).choose p.1 * (9 : ℕ).choose p.2)
        (fun _ _ ↦ Nat.zero_le _) hmem
      norm_num [Nat.choose] at hh
      exact (Nat.mul_le_mul_right 126 ih).trans hh
  have upper : (12 * t).choose t ≤ 60 ^ t := by
    have hh := single_le_sum
      (f := fun i ↦ (1 : ℕ) ^ i * 4 ^ (12 * t - i) * (12 * t).choose i)
      (fun _ _ ↦ Nat.zero_le _) (show t ∈ range (12 * t + 1) by simp; omega)
    have bin := add_pow (1 : ℕ) 4 (12 * t)
    simp only [Nat.cast_id] at bin
    rw [← bin] at hh
    simp only [one_pow, one_mul] at hh
    rw [show 12 * t - t = 11 * t by omega, pow_mul, pow_mul] at hh
    have hw := pow_le_pow_left' (show (1 + 4 : ℕ) ^ 12 ≤ 4 ^ 11 * 60 by norm_num) t
    rw [mul_pow] at hw
    exact (Nat.mul_le_mul_left_iff (by positivity : 0 < ((4 : ℕ) ^ 11) ^ t)).mp (hh.trans hw)
  have grow : 2 * 60 ^ t < 126 ^ t := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have h := pow_le_pow_left' (show (60 : ℕ) ≤ 126 by norm_num) j
    have hp : 0 < (126 : ℕ) ^ j := by positivity
    rw [pow_succ, pow_succ]
    omega
  have lhs := (Nat.choose_le_choose t (by omega : 10 * t + 1 + t ≤ 12 * t)).trans upper
  have rhs := (blocks t).trans (Nat.choose_le_choose (5 * t) (by omega : 9 * t ≤ 10 * t + 1 - t))
  omega

set_option maxRecDepth 4096 in
/-- The two-tail bound covers the first and last 31 ranks at `(n,k)=(159,79)`. -/
theorem two_tail_count_159 : 2 * (159 + 30).choose 30 < (159 - 30).choose 79 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  change 2 * 65183833805112926921227698072368784 < 1828256793482238093393785743858493760
  norm_num

end WeightedChains.DThree
