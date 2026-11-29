import WeightedChains.DThree.PathPolynomial.Check

/-! The four-letter central-residue conjecture for separation two, in all dimensions. -/

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

private theorem central_iff {n : ℕ} (x : Word n) :
    phase 2 x = (lowerMiddleRank n 3 : ℕ) ↔ rank x % 7 = (3*n/2)%7 := by
  rw [phase,ZMod.natCast_eq_natCast_iff]
  simp only [Nat.ModEq,lowerMiddleRank,Nat.mul_comm n 3]

theorem finite_case {n : ℕ} (hn : 2 ≤ n) (hc : check n = true)
    (B : Finset (Word n)) (hB : KSeparated (B : Set (Word n)) 2) :
    B.card ≤ (lowerResidueFinset n 3 2).card ∧
      (B.card = (lowerResidueFinset n 3 2).card ↔
        B = lowerResidueFinset n 3 2 ∨ B = upperResidueFinset n 3 2) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  apply cardinality_and_uniqueness_of_residues (by omega) hn B
  intro hmax
  let r : Phase 2 := (lowerMiddleRank (m+2) 3 : ℕ)
  obtain ⟨hits,hsupp⟩ := tight_of_cover (certificate (m+2)) (certificate_pos _) (threshold _) r
    (fun x ↦ (checked_word hc x).1) (fun x h ↦ (checked_word hc x).2.1 ((central_iff x).mp h))
    B hB (hmax r)
  by_cases h : 2 < m+2
  · exact hits.eq_global_family (by omega) h
  · have h2 : m+2 = 2 := by omega
    refine ⟨r,eq_of_subset_of_card_le ?_ (hmax r)⟩
    intro x hx
    apply mem_family.mpr
    apply (central_iff x).mpr
    by_contra ho
    exact (checked_word hc x).2.2.2 h2 ho |>.ne (hsupp x hx).symm

private noncomputable def block12 (hc : check 12 = true) : FractionalBlock 2 12 (1/250 : ℝ) where
  coverage x := (249 / (250 * (threshold 12 : ℝ))) * score (charges (certificate 12)) (typeOf x)
  lower x := by
    have h := (checked_word hc x).1
    have hr : (threshold 12 : ℝ) ≤ score (charges (certificate 12)) (typeOf x) := by exact_mod_cast h
    have hd : (0:ℝ) < threshold 12 := by norm_num [threshold,Nat.factorial]
    field_simp
    linarith
  upper x := by
    have h := (checked_word hc x).2.2.1 rfl
    have hr : 249*(score (charges (certificate 12)) (typeOf x) : ℝ) ≤ 250*threshold 12 := by exact_mod_cast h
    have hd : (0:ℝ) < threshold 12 := by norm_num [threshold,Nat.factorial]
    field_simp
    linarith
  dual g hg := by
    have h := score_nonpos (certificate 12) (m := 10) g hg
    simp_rw [mul_assoc]
    rw [← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

private theorem decay {s : ℕ} (hs : 2 ≤ s) : 1024 * (12*((s:ℝ)+1)) * (1/250:ℝ)^s < 1 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h : (12*((t:ℝ)+1+1))*(1/250) ≤ 12*(t+1) := by
      have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
      linarith
    rw [Nat.cast_succ,pow_succ]
    calc
      _ = 1024*((12*((t:ℝ)+1+1))*(1/250))*(1/250)^t := by ring
      _ ≤ 1024*(12*((t:ℝ)+1))*(1/250)^t := by gcongr
      _ < 1 := ih

theorem large_case (hc : check 12 = true) {n : ℕ} (hn : 27 ≤ n)
    (B : Finset (Word n)) (hB : KSeparated (B : Set (Word n)) 2) :
    B.card ≤ (lowerResidueFinset n 3 2).card ∧
      (B.card = (lowerResidueFinset n 3 2).card ↔
        B = lowerResidueFinset n 3 2 ∨ B = upperResidueFinset n 3 2) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = 2+(m+1) := ⟨n-3,by omega⟩
  let s := m/12
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hu : (m:ℝ)+1 ≤ 12*((s:ℝ)+1) := by
    exact_mod_cast (show m+1 ≤ 12*(s+1) by dsimp [s]; omega)
  obtain ⟨S,hS,hsize⟩ := exists_small_tests 2
  have hsize' : (S.card : ℝ) ≤ 64 := by exact_mod_cast hsize
  apply cardinality_and_uniqueness_of_residues (by omega) (by omega) B
  apply eq_residue_of_contraction (by omega) (by positivity : (0:ℝ) ≤ (1/250)^s)
    ((block12 hc).contracts (n := m) s (by dsimp [s]; omega)) hS _ B hB
  clear hc
  have hp : (0:ℝ) ≤ (1/250)^s := by positivity
  calc
    _ ≤ (4:ℝ)^(2-1:ℕ)*4*(12*((s:ℝ)+1))*64*(1/250)^s := by
      apply mul_le_mul_of_nonneg_right _ hp
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hsize' (Nat.cast_nonneg _)
        (by positivity)
    _ = 1024*(12*((s:ℝ)+1))*(1/250)^s := by ring
    _ < 1 := decay hs

end WeightedChains.DThree.PathPolynomial
