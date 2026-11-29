import WeightedChains.DThree.PathPolynomial.Fractional

/-! The four-letter polynomial identity, the deficit inequality for a
weighted set of reserved paths, and the rank-routing alternatives. -/

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

section Polynomials
variable {R : Type*} [CommSemiring R]

/-- Complete homogeneous polynomial of degree j in the two endpoint letters. -/
def homogeneous (x z : R) : ℕ → R
  | 0 => 1
  | j+1 => x^(j+1) + z * homogeneous x z j

theorem homogeneous_split (x z : R) (j : ℕ) :
    (x+z)*homogeneous x z (j+1) = homogeneous x z (j+2) + x*z*homogeneous x z j := by
  simp only [homogeneous,pow_succ]
  ring

/-- A path that completes one digit before starting the next. -/
def basic (x a b z : R) : ℕ → R
  | 0 => 1
  | j+1 => homogeneous x z (j+1) + (a+b)*homogeneous x z j

theorem four_letter_split (x a b z : R) (j : ℕ) :
    (x+a+b+z)*basic x a b z (j+1) =
      basic x a b z (j+2) + (a+b)*basic x a b z (j+1) + x*z*basic x a b z j := by
  cases j with
  | zero => simp [basic,homogeneous]; ring
  | succ j => simp only [basic,homogeneous,pow_succ]; ring

end Polynomials

/-- Charge all the reserved paths at once. A point whose weight has already
been spent in the reserved block only contributes its uncovered fraction. -/
theorem reserve_weighted {a b n k : ℕ} (F : Blocks a b n) {e : ℝ}
    (he : 0 ≤ e) (hc : Contracts k b e) (g : Word n → ℝ) (hg : Admissible k g)
    (w : Word a → ℝ) (hl : ∀ u, 0 ≤ w u) (hu : ∀ u, w u ≤ 1) :
    ∑ x, g x ≤ (∑ u, w u * ∑ v, g (F.equiv (u,v))) + e*∑ x, max (g x) 0 := by
  let G (u : Word a) := ∑ v, g (F.equiv (u,v))
  let P (u : Word a) := ∑ v, max (g (F.equiv (u,v))) 0
  have hp (u) : 0 ≤ e*P u := mul_nonneg he (sum_nonneg (fun _ _ ↦ le_max_right _ _))
  have h (u) : G u ≤ w u*G u + e*P u := by
    have hslice := hc _ (hg.slice F u)
    have hm := mul_le_mul_of_nonneg_left hslice (sub_nonneg.mpr (hu u))
    change (1-w u)*G u ≤ (1-w u)*(e*P u) at hm
    have hmax := mul_le_mul_of_nonneg_right (show 1-w u ≤ 1 by linarith [hl u]) (hp u)
    linarith
  have hall := sum_le_sum (s := univ) (fun u _ ↦ h u)
  rw [sum_add_distrib,← mul_sum] at hall
  simpa only [F.sum_eq] using hall

/-- Testing the contraction against two residue indicators gives a necessary
lower bound on its constant, even though both families hit every path. -/
theorem contraction_residue_spread {n k : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hc : Contracts k n e) (r s : Phase k) :
    (1-e)*(family n k s).card ≤ (family n k r).card := by
  have ha : Admissible k (excess (family n k s) k r) := by
    intro T hT
    simp only [excess,sum_sub_distrib,sum_mark,mem_family,hT.card_family,sub_self,le_refl]
  have h := hc _ ha
  rw [excess_total] at h
  have bound (x : Word n) : max (excess (family n k s) k r x) 0 ≤ mark (fun y ↦ phase k y = s) x := by
    simp only [excess,mark,mem_family]
    split_ifs <;> norm_num
  have total := sum_le_sum (s := univ) (fun x _ ↦ bound x)
  rw [sum_mark] at total
  change _ ≤ ((family n k s).card : ℝ) at total
  have hle := h.trans (mul_le_mul_of_nonneg_left total he)
  linarith

private theorem cubic_decay {k j : ℕ} (hk : 2 ≤ k) (hj : 16*k ≤ j) :
    4^(2*k+1) * (512*k^2) * (j+1) < 2^j := by
  have hpow : k ≤ 2^k := Nat.lt_two_pow_self.le
  induction j, hj using Nat.le_induction with
  | base =>
    calc
      _ ≤ 4^(2*k+1) * (512*(2^k)^2) * (32*2^k) := by gcongr; omega
      _ = 2^(7*k+16) := by
        rw [show 4 = 2^2 by norm_num, show 512 = 2^9 by norm_num, show 32 = 2^5 by norm_num]
        simp only [← pow_mul, ← pow_add]
        congr 1
        omega
      _ < 2^(16*k) := Nat.pow_lt_pow_right (by omega) (by omega)
  | succ j _ ih =>
    calc
      _ ≤ 4^(2*k+1) * (512*k^2) * ((j+1)*2) := by gcongr; omega
      _ = (4^(2*k+1) * (512*k^2) * (j+1))*2 := by ring
      _ < 2^j*2 := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = _ := (pow_succ ..).symm

/-- A block with the coverage bounds of the synchronous path polynomial
gives the explicit cubic threshold in the manuscript. -/
theorem cubic_of_block {n k : ℕ} (hk : 2 ≤ k) (hn : k+1+8192*k^3 ≤ n)
    (C : FractionalBlock k (64*k^2) (7/8 : ℝ))
    (B : Finset (Cube n 3)) (hB : KSeparated (B : Set (Cube n 3)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = k+(m+1) := ⟨n-k-1,by omega⟩
  let j := m/(512*k^2)
  have hd : 0 < 512*k^2 := by positivity
  have hj : 16*k ≤ j := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    nlinarith only [hn]
  have hbs : 64*k^2*(8*j) ≤ m := by
    rw [show 64*k^2*(8*j) = 512*k^2*j by ring]
    exact Nat.mul_div_le _ _
  have hu : m+1 ≤ 512*k^2*(j+1) := by
    have h₁ := Nat.mod_lt m hd
    have h₂ := Nat.mod_add_div m (512*k^2)
    dsimp [j]
    rw [Nat.mul_succ]
    omega
  have hg : (4:ℝ)^(2*k+1)*(512*(k:ℝ)^2)*((j:ℝ)+1) < (2:ℝ)^j := by
    exact_mod_cast cubic_decay hk hj
  have hup : (m:ℝ)+1 ≤ 512*(k:ℝ)^2*((j:ℝ)+1) := by exact_mod_cast hu
  have hq : (7/8:ℝ)^(8*j) ≤ (1/2:ℝ)^j := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  obtain ⟨S, hS, hsize⟩ := exists_small_tests k
  have hsize' : (S.card:ℝ) ≤ (4:ℝ)^(k+1) := by exact_mod_cast hsize
  apply cardinality_and_uniqueness_of_residues hk (by omega) B
  apply eq_residue_of_contraction hk (by positivity : (0:ℝ) ≤ (7/8)^(8*j))
    (C.contracts (8*j) hbs) hS _ B hB
  have he : (4:ℝ)^(k-1)*4*4^(k+1) = 4^(2*k+1) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  calc
    _ ≤ (4:ℝ)^(k-1)*4*(512*(k:ℝ)^2*((j:ℝ)+1))*4^(k+1)*(1/2:ℝ)^j := by gcongr
    _ = ((4:ℝ)^(k-1)*4*4^(k+1))*(512*(k:ℝ)^2)*((j:ℝ)+1)*(1/2:ℝ)^j := by ring
    _ = ((4:ℝ)^(2*k+1)*(512*(k:ℝ)^2)*((j:ℝ)+1))/(2:ℝ)^j := by rw [he,div_pow,one_pow]; ring
    _ < 1 := (div_lt_one (by positivity)).mpr hg

/-- The three bit moves in the growing-separation argument. The real variables
u and v below are the deficits of the low and high bit counts. -/
theorem routing_alternatives {k s t A B : ℝ} (hk : 2048 ≤ k)
    (hs : k/16 < s) (ht : s+t = 3*k+1) (hg : s-1/2 ≤ A+2*B) :
    (s/3 + k/512 ≤ A+B) ∨
    (s ≤ 2*k ∧ k/32 ≤ 2*B-(s/2+1)) ∨
    (2*k < s ∧ t ≤ k+1 ∧ k/4 ≤ -2*A-t ∧ (t ≤ k/16 → k/2 ≤ -A-t)) := by
  by_cases hm : s/3+k/512 ≤ A+B
  · exact Or.inl hm
  · by_cases h : s ≤ 2*k
    · exact Or.inr (Or.inl ⟨h,by linarith⟩)
    · exact Or.inr (Or.inr ⟨by linarith,by linarith,by linarith,fun _ ↦ by linarith⟩)

end WeightedChains.DThree.PathPolynomial
