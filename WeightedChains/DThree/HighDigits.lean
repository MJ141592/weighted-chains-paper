import WeightedChains.DThree.Eventual.Peaks

/-! A separated family can beat two equally large noncentral residues inside
their union. Consequently the normalized residue inequality is false in
general, even though it certifies the conjecture in some dimensions. -/

namespace WeightedChains.DThree.HighDigits
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section

/-- Number of coordinates whose high bit is set. -/
def high {n : ℕ} (x : Word n) : ℕ := ∑ i, (x i).val / 2

theorem high_le_add_distance {n : ℕ} (x y : Word n) :
    high y ≤ high x + hammingDistance x y := by
  have hd : hammingDistance x y = ∑ i, if x i ≠ y i then 1 else 0 := by
    simp [hammingDistance,differingCoordinates,card_filter]
  rw [high,high,hd,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : x i = y i
  · simp [h]
  · have hlt := (y i).isLt
    simp only [if_pos h]
    change (y i).val / 2 ≤ (x i).val / 2 + 1
    omega

/-- Count low and high bits separately. -/
private def binSum (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (n+1), n.choose i * f i

private theorem bin_add (n : ℕ) (f g : ℕ → ℕ) :
    binSum n (fun i ↦ f i + g i) = binSum n f + binSum n g := by
  simp [binSum,mul_add,sum_add_distrib]

private theorem bin_succ (n : ℕ) (f : ℕ → ℕ) :
    binSum (n+1) f = binSum n f + binSum n (fun i ↦ f (i+1)) := by
  unfold binSum
  rw [sum_range_succ' (n := n+1)]
  simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib, Nat.choose_zero_right, one_mul]
  rw [sum_range_succ' (n := n) (f := fun i ↦ n.choose i * f i)]
  rw [sum_range_succ (n := n) (f := fun i ↦ n.choose (i+1) * f (i+1))]
  simp
  omega

private theorem high_insert {n : ℕ} (d : Digit) (x : Word n) :
    high ((0 : Fin (n+1)).insertNth d x) = d.val / 2 + high x := by
  unfold high
  rw [Fin.sum_univ_succAbove _ (0 : Fin (n+1))]
  simp

theorem bit_count (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ x : Word n, f (rank x) (high x)) =
      binSum n (fun u ↦ binSum n (fun v ↦ f (u+2*v) v)) := by
  induction n generalizing f with
  | zero => simp [binSum,rank,high]
  | succ n ih =>
    let e := Fin.insertNthEquiv (fun _ : Fin (n+1) ↦ Digit) 0
    rw [← e.sum_comp,Fintype.sum_prod_type,Fin.sum_univ_four]
    change (∑ x : Word n, f (rank ((0 : Fin (n+1)).insertNth (0 : Digit) x)) (high ((0 : Fin (n+1)).insertNth (0 : Digit) x))) +
      (∑ x : Word n, f (rank ((0 : Fin (n+1)).insertNth (1 : Digit) x)) (high ((0 : Fin (n+1)).insertNth (1 : Digit) x))) +
      (∑ x : Word n, f (rank ((0 : Fin (n+1)).insertNth (2 : Digit) x)) (high ((0 : Fin (n+1)).insertNth (2 : Digit) x))) +
      (∑ x : Word n, f (rank ((0 : Fin (n+1)).insertNth (3 : Digit) x)) (high ((0 : Fin (n+1)).insertNth (3 : Digit) x))) = _
    simp only [rank_insert,high_insert]
    change (∑ x : Word n, (fun r h ↦ f (0+r) (0+h)) (rank x) (high x))
      + (∑ x : Word n, (fun r h ↦ f (1+r) (0+h)) (rank x) (high x))
      + (∑ x : Word n, (fun r h ↦ f (2+r) (1+h)) (rank x) (high x))
      + (∑ x : Word n, (fun r h ↦ f (3+r) (1+h)) (rank x) (high x)) = _
    rw [ih (fun r h ↦ f (0+r) (0+h)), ih (fun r h ↦ f (1+r) (0+h)),
      ih (fun r h ↦ f (2+r) (1+h)), ih (fun r h ↦ f (3+r) (1+h)), bin_succ]
    simp only [bin_succ,bin_add, Nat.mul_add,Nat.mul_one,zero_add]
    simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    simp only [show ∀ t : ℕ, 1+(2+t) = 3+t by omega]
    ac_rfl

def part (r h : ℕ) : Bool := (r%19 == 11 && h ≤ 3) || (r%19 == 9 && 10 ≤ h)

def mixed : Finset (Word 13) := univ.filter fun x ↦ part (rank x) (high x)

private theorem two_cases {x : Word 13} (hx : x ∈ mixed) :
    (phase 6 x = (11 : ℕ) ∧ high x ≤ 3) ∨ (phase 6 x = (9 : ℕ) ∧ 10 ≤ high x) := by
  have h := (mem_filter.mp hx).2
  simp only [part,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨hr,hh⟩ | ⟨hr,hh⟩
  · exact Or.inl ⟨(ZMod.natCast_eq_natCast_iff ..).mpr (by exact hr),by simpa using hh⟩
  · exact Or.inr ⟨(ZMod.natCast_eq_natCast_iff ..).mpr (by exact hr),by simpa using hh⟩

theorem mixed_separated : KSeparated (mixed : Set (Word 13)) 6 := by
  intro x y hx hy hxy hne
  by_contra! near
  have h₁ := high_le_add_distance x y
  have h₂ := high_le_add_distance y x
  rw [hammingDistance_comm y x] at h₂
  rcases two_cases hx with hx | hx <;> rcases two_cases hy with hy | hy
  · exact hne (phase_inj_on_comparable hxy near (hx.1.trans hy.1.symm))
  · omega
  · omega
  · exact hne (phase_inj_on_comparable hxy near (hx.1.trans hy.1.symm))

private theorem count_filter (p : ℕ → ℕ → Bool) :
    (univ.filter (fun x : Word 13 ↦ p (rank x) (high x))).card =
      binSum 13 (fun u ↦ binSum 13 (fun v ↦ if p (u+2*v) v then 1 else 0)) := by
  rw [Finset.card_filter]
  exact (bit_count 13 (fun r h ↦ if p r h then 1 else 0))

private theorem count_phase (s : ℕ) :
    (family 13 6 (s : Phase 6)).card =
      binSum 13 (fun u ↦ binSum 13 (fun v ↦ if (u+2*v)%19 == s%19 then 1 else 0)) := by
  have ids : family 13 6 (s : Phase 6) = univ.filter (fun x : Word 13 ↦ (rank x)%19 == s%19) := by
    ext x
    simp only [mem_family,mem_filter,mem_univ,true_and,beq_iff_eq,phase,ZMod.natCast_eq_natCast_iff]
    rfl
  rw [ids]
  exact count_filter (fun r _ ↦ r%19 == s%19)

set_option maxRecDepth 16384 in
/-- An exact failure of the modular Lubell bound. -/
theorem mixed_counts :
    mixed.card = 1022606 ∧ (family 13 6 (11 : Phase 6)).card = 947024 ∧
      (family 13 6 (9 : Phase 6)).card = 947024 ∧
      (family 13 6 (0 : Phase 6)).card = 6506800 := by
  change (univ.filter (fun x : Word 13 ↦ part (rank x) (high x))).card = _ ∧ _
  rw [count_filter]
  have a := count_phase 11
  have b := count_phase 9
  have c := count_phase 0
  norm_num only [Nat.cast_ofNat,Nat.cast_zero] at a b c
  rw [a,b,c]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Uniform normalization by the size of each member's own phase fails. -/
theorem mixed_normalized_sum_gt_one :
    1 < ∑ x ∈ mixed, (1 : ℚ) / (family 13 6 (phase 6 x)).card := by
  have h (x) (hx : x ∈ mixed) : (family 13 6 (phase 6 x)).card = 947024 := by
    rcases two_cases hx with e | e
    · rw [e.1, Nat.cast_ofNat]
      exact mixed_counts.2.1
    · rw [e.1, Nat.cast_ofNat]
      exact mixed_counts.2.2.1
  rw [sum_congr rfl (fun x hx ↦ congrArg (fun a : ℕ ↦ (1 : ℚ)/a) (h x hx))]
  simp only [sum_const,nsmul_eq_mul,mixed_counts.1]
  norm_num

end
end WeightedChains.DThree.HighDigits
