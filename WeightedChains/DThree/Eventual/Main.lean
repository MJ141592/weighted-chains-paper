import WeightedChains.DThree.Eventual.Residues
import WeightedChains.DThree.Eventual.Peaks

/-! The central-residue conjecture in the four-letter cube at fixed separation. -/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube

/-- Once an extremizer is a residue, the peak comparison identifies it. -/
theorem cardinality_and_uniqueness_of_residues {k n : ℕ} (hk : 2 ≤ k) (hn2 : 2 ≤ n) (B : Finset (Cube n 3))
    (residue : (∀ r, (family n k r).card ≤ B.card) → ∃ r, B = family n k r) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  have hsym := card_lowerResidueFinset_eq_card_upperResidueFinset n 3 k
  have optimum (hle : (lowerResidueFinset n 3 k).card ≤ B.card) :
      B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k := by
    obtain ⟨r,rfl⟩ := residue (fun r ↦
      (largest_residue hk hn2 r).1.trans hle)
    exact (largest_residue hk hn2 r).2 (le_antisymm (largest_residue hk hn2 r).1 hle)
  have sizes (h : B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) :
      B.card = (lowerResidueFinset n 3 k).card := by rcases h with rfl|rfl; rfl; exact hsym.symm
  refine ⟨?_,fun h ↦ optimum h.ge,sizes⟩
  by_contra! hb
  exact hb.ne (sizes (optimum hb.le)).symm

/-- An explicit sufficient inequality for the exact bound and both equality cases. -/
theorem cardinality_and_uniqueness_of_criterion {k m s : ℕ} (hk : 2 ≤ k) (hs : k*s ≤ m)
    (hsmall : (4:ℝ)^(k-1) * 4 * (m+1) * 4^(k+1) * (ratio (k-1))^s < 1)
    (B : Finset (Cube (k+(m+1)) 3)) (hB : KSeparated (B : Set (Cube (k+(m+1)) 3)) k) :
    B.card ≤ (lowerResidueFinset (k+(m+1)) 3 k).card ∧
      (B.card = (lowerResidueFinset (k+(m+1)) 3 k).card ↔
        B = lowerResidueFinset (k+(m+1)) 3 k ∨ B = upperResidueFinset (k+(m+1)) 3 k) := by
  obtain ⟨S,hS,hsize⟩ := exists_small_tests k
  have hc : Cover k (ratio (k-1)) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact cover_rows l
  have hsize' : (S.card : ℝ) ≤ (4:ℝ)^(k+1) := by exact_mod_cast hsize
  have hpow := pow_nonneg hc.1 s
  apply cardinality_and_uniqueness_of_residues hk (by omega) B
  apply eq_residue_of_criterion hk hc hS hs _ B hB
  exact lt_of_le_of_lt (by gcongr) hsmall

private theorem half_block (j : ℕ) : (ratio j)^(4^j) ≤ (1/2 : ℝ) := by
  let D : ℕ := 4^j
  let u : ℝ := 1 / D
  have hp : 0 < (D:ℝ) := by dsimp [D]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have he : 1 + (D:ℝ)*u = 2 := by dsimp [u]; field_simp; ring
  have hbern := one_add_mul_le_pow (by linarith : -2 ≤ u) D
  rw [he] at hbern
  have hratio : ratio j = 1-u := by simp [ratio,u,D]
  have hq := (cover_ratio j).1
  have hb : (1+u)*(ratio j) ≤ 1 := by rw [hratio]; nlinarith [sq_nonneg u]
  have h := mul_le_mul_of_nonneg_right hbern (pow_nonneg hq D)
  rw [← mul_pow] at h
  have hh : ((1+u)*(ratio j))^D ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) hq) hb
  change (ratio j)^D ≤ _
  linarith

private theorem geometric_bound {k t : ℕ} (hk : 2 ≤ k) (ht : 12*k ≤ t) :
    k * 4^(3*k) * (t+1) < 2^t := by
  have hkpow : k ≤ 2^k := (Nat.lt_two_pow_self).le
  induction t, ht using Nat.le_induction with
  | base =>
    calc
      k * 4^(3*k) * (12*k+1) ≤ (2^k) * 4^(3*k) * (16*2^k) := by gcongr; omega
      _ = 2^(8*k+4) := by
        rw [show 4 = 2^2 by norm_num, show 16 = 2^4 by norm_num, ← pow_mul]
        simp only [← pow_add]
        congr 1
        omega
      _ < 2^(12*k) := Nat.pow_lt_pow_right (by omega) (by omega)
  | succ t _ ih =>
    calc
      k * 4^(3*k) * (t+1+1) ≤ k * 4^(3*k) * (2*(t+1)) := by gcongr; omega
      _ = (k * 4^(3*k) * (t+1))*2 := by ring
      _ < 2^t*2 := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = _ := (pow_succ ..).symm

/-- A closed-form threshold, uniform in both parameters. -/
theorem uniform_cardinality_and_uniqueness {k n : ℕ} (hk : 2 ≤ k)
    (hn : k+1+3*k^2*4^k ≤ n) (B : Finset (Cube n 3))
    (hB : KSeparated (B : Set (Cube n 3)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = k+(m+1) := ⟨n-k-1,by omega⟩
  let D : ℕ := 4^(k-1)
  have hD : 0 < D := by dsimp [D]; positivity
  let t := m/(k*D)
  have hkd : 0 < k*D := Nat.mul_pos (by omega) hD
  have ht : 12*k ≤ t := by
    apply (Nat.le_div_iff_mul_le hkd).mpr
    have he : 4^k = D*4 := by dsimp [D]; rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [he] at hn
    nlinarith only [hn]
  have hsm : k*(D*t) ≤ m := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le _ _
  have hupper : m+1 ≤ k*D*(t+1) := by
    have h1 := Nat.mod_lt m hkd
    have h2 := Nat.mod_add_div m (k*D)
    dsimp [t]
    rw [Nat.mul_succ]
    omega
  apply cardinality_and_uniqueness_of_criterion hk hsm _ B hB
  have hq := (cover_ratio (k-1)).1
  have hpow : (ratio (k-1))^(D*t) ≤ (1/2:ℝ)^t := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hq _) (half_block _) t
  have he : D*4*4^(k+1)*D = 4^(3*k) := by
    dsimp [D]
    rw [← pow_succ, ← pow_add, ← pow_add]
    congr 1
    omega
  have he' : (D:ℝ)*4*4^(k+1)*D = (4:ℝ)^(3*k) := by exact_mod_cast he
  have hup : (m:ℝ)+1 ≤ (k:ℝ)*D*((t:ℝ)+1) := by exact_mod_cast hupper
  have hgeom : (k:ℝ)*4^(3*k)*((t:ℝ)+1) < (2:ℝ)^t := by exact_mod_cast geometric_bound hk ht
  have hdcast : (4:ℝ)^(k-1) = D := by dsimp [D]; norm_cast
  rw [hdcast]
  calc
    _ ≤ (D:ℝ)*4*((k:ℝ)*D*((t:ℝ)+1))*4^(k+1)*(1/2:ℝ)^t := by gcongr
    _ = ((D:ℝ)*4*4^(k+1)*D)*k*((t:ℝ)+1)*(1/2:ℝ)^t := by ring
    _ = ((k:ℝ)*4^(3*k)*((t:ℝ)+1))/(2:ℝ)^t := by rw [he',div_pow,one_pow]; ring
    _ < 1 := (div_lt_one (by positivity)).mpr hgeom

/-- At fixed k ≥ 2, all sufficiently high dimensions satisfy the paper's exact
cardinality bound and its full equality classification for d = 3. -/
theorem eventual_cardinality_and_uniqueness {k : ℕ} (hk : 2 ≤ k) :
    ∃ N, ∀ n ≥ N, ∀ B : Finset (Cube n 3), KSeparated (B : Set (Cube n 3)) k →
      B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) :=
  ⟨_,fun _ hn B hB ↦ uniform_cardinality_and_uniqueness hk hn B hB⟩

private theorem two_decay (s : ℕ) (hs : 40 ≤ s) :
    1024 * (2*(s:ℝ)+2) * (3/4:ℝ)^s < 1 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h : (2*((s:ℝ)+1)+2)*(3/4) ≤ 2*s+2 := by
      have hs' : (40:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = 1024*((2*((s:ℝ)+1)+2)*(3/4))*(3/4:ℝ)^s := by ring
      _ ≤ 1024*(2*(s:ℝ)+2)*(3/4:ℝ)^s := by gcongr
      _ < 1 := ih

/-- For k = 2 the proof gives an explicit, uniform threshold of 83 coordinates. -/
theorem two_cardinality_and_uniqueness {n : ℕ} (hn : 83 ≤ n)
    (B : Finset (Cube n 3)) (hB : KSeparated (B : Set (Cube n 3)) 2) :
    B.card ≤ (lowerResidueFinset n 3 2).card ∧
      (B.card = (lowerResidueFinset n 3 2).card ↔
        B = lowerResidueFinset n 3 2 ∨ B = upperResidueFinset n 3 2) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = 2+(m+1) := ⟨n-3,by omega⟩
  let s := m/2
  have hlo : 40 ≤ s := by dsimp [s]; omega
  have hup : m+1 ≤ 2*s+2 := by dsimp [s]; omega
  apply cardinality_and_uniqueness_of_criterion (k := 2) (s := s) (by norm_num) (by dsimp [s]; omega) _ B hB
  have hratio : ratio (2-1) = 3/4 := by norm_num [ratio]
  rw [hratio]
  norm_num
  have hm : (m:ℝ)+1 ≤ 2*(s:ℝ)+2 := by exact_mod_cast hup
  calc
    _ = 1024*((m:ℝ)+1)*(3/4:ℝ)^s := by ring
    _ ≤ 1024*(2*(s:ℝ)+2)*(3/4:ℝ)^s := by gcongr
    _ < 1 := two_decay s hlo

end WeightedChains.DThree.Eventual
