import WeightedChains.DThree.BandTransport

/-!
# Paying the scheduled resets

The budget of an ordinary edge is a decreasing sequence along the ray
that replaces zeros by threes. Future resets use its initial portion.
At the last active offset the next weight is still available, even if
the ray ends before the end of the time window.
-/

namespace WeightedChains.DThree.SerialBudget
open Finset

/-- The two possible time differences for the serial path at an
ordinary increment of digit i. All indices of steps start at one. -/
def Uses (k j i h p : ℕ) : Prop :=
  (h = j + (3-i) + 3*p) ∨
  (p < k ∧ j = h + 1 + i + 3*(k-1-p))

theorem disjoint_offsets {k D j i h h' p : ℕ} (short : 2*D < k)
    (time : j ≤ D) (end₁ : h ≤ D) (end₂ : h' ≤ D)
    (first : Uses k j i h p) (second : Uses k j i h' p) :
    h = h' ∧ (p ≤ D ∨ k-1-D ≤ p) := by
  unfold Uses at first second
  omega

/-- Per unit increase in offset the future time increases by three.
The threshold moves faster than the imbalance. -/
theorem stagger {a : ℝ} (X cutoff : ℕ → ℝ)
    (motion : ∀ p, X (p+1) ≤ X p + 2)
    (shift : ∀ p, cutoff p + (2+a) ≤ cutoff (p+1))
    {p q : ℕ} (le : p ≤ q) :
    X q - cutoff q + (q-p : ℕ) * a ≤ X p - cutoff p := by
  induction q, le using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    rw [Nat.succ_sub h,Nat.cast_succ,add_mul,one_mul]
    linarith only [ih, motion q, shift q]

/-- In the interval from the first collar offset p to the final active
offset q, at most 1 + width / a offsets can be charged. -/
theorem width_bound {a width : ℝ} (X cutoff : ℕ → ℝ)
    (motion : ∀ p, X (p+1) ≤ X p + 2)
    (shift : ∀ p, cutoff p + (2+a) ≤ cutoff (p+1))
    {p q : ℕ} (le : p ≤ q)
    (first : X p - cutoff p ≤ width) (last : cutoff q ≤ X q) :
    (q+1-p : ℕ) * a ≤ width + a := by
  have h := stagger X cutoff motion shift le
  rw [Nat.succ_sub le,Nat.cast_succ,add_mul,one_mul]
  linarith

/-- Algebraic form of the two factorial identities. The first four
inputs are counts on the receiving word. The multiplier w is its mass. -/
theorem serial_balance (a b c d w : ℝ) (pos : 0 < b+c+d) :
    b*w/(b+c+d) + c*w/(b+c+d) + d*w/(b+c+d) = w ∧
    a*w/(b+c+d+1) + b*w/(b+c+d) + c*w/(b+c+d) +
      (d*w/(b+c+d) - a*w/(b+c+d+1)) = w := by
  have h : b*w/(b+c+d) + c*w/(b+c+d) + d*w/(b+c+d) = w := by
    rw [← add_div, ← add_div, div_eq_iff pos.ne']
    ring
  exact ⟨h,by linarith⟩

/-- The basic positive charge pays at least (d-a)/n of the row. -/
theorem serial_margin {a b c d w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : a < d) (hw : 0 ≤ w) :
    (d-a)*w/(a+b+c+d) ≤ d*w/(b+c+d) - a*w/(b+c+d+1) := by
  have pos : 0 < b+c+d := by linarith
  calc
    _ ≤ (d-a)*w/(b+c+d) :=
      div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hi.le) hw) pos (by linarith)
    _ ≤ _ := by
      rw [sub_mul,sub_div]
      exact sub_le_sub_left (div_le_div_of_nonneg_left (mul_nonneg ha hw) pos (by linarith)) _

/-- Reserving any initial subset of offsets costs at most the
telescoping difference through the last active one. The allowance for
supplements is calculated there, independently of the later offsets. -/
theorem budget (W : ℕ → ℝ) (decr : Antitone W) (active : Finset ℕ)
    (extra : ℕ → ℝ) {q : ℕ} (last : ∀ i ∈ active, i ≤ q)
    {other : ℝ} (room : (∑ i ∈ active, extra i) + other ≤ W (q+1)) :
    (∑ i ∈ active, (W i - W (i+1) + extra i)) + other ≤ W 0 := by
  have h : (∑ i ∈ active, (W i - W (i+1))) ≤ W 0 - W (q+1) := by
    rw [← sum_range_sub' W (q+1)]
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (last i hi))
    · exact fun i _ _ ↦ sub_nonneg.mpr (decr (Nat.le_succ i))
  rw [sum_add_distrib]
  linarith

/-- A single collar charge can be paid even if the next term vanishes. -/
theorem one_supplement (W : ℕ → ℝ) (decr : Antitone W) (active : Finset ℕ)
    {q : ℕ} (last : ∀ i ∈ active, i ≤ q) {s other : ℝ}
    (nonneg : 0 ≤ W (q+1)) (small : s ≤ 1) (room : other ≤ W (q+1)/2) :
    (∑ i ∈ active, (W i - W (i+1) + if i = q then s * W (q+1)/4 else 0)) +
      other ≤ W 0 := by
  apply budget W decr active (fun i ↦ if i = q then s * W (q+1)/4 else 0) last
  rw [sum_ite_eq']
  split <;> nlinarith

/-- In a longer collar all terms can be compared to the last unused
one. The only length factor is the number of charged collar offsets. -/
theorem several_supplements (W : ℕ → ℝ) (decr : Antitone W)
    (active collar : Finset ℕ) {q : ℕ} (last : ∀ i ∈ active, i ≤ q)
    (s : ℕ → ℝ) {C δ other : ℝ} (hδ : 0 ≤ δ) (nonneg : 0 ≤ W (q+1))
    (small : ∀ i ∈ collar, s i ≤ δ)
    (ratio : ∀ i ∈ collar, W (i+1) ≤ C * W (q+1))
    (few : (collar.card : ℝ) * δ * C ≤ 2) (room : other ≤ W (q+1)/2) :
    (∑ i ∈ active, (W i - W (i+1) + if i ∈ collar then s i * W (i+1)/4 else 0)) +
      other ≤ W 0 := by
  apply budget W decr active (fun i ↦ if i ∈ collar then s i * W (i+1)/4 else 0) last
  rw [← sum_filter]
  have hC : 0 ≤ C * W (q+1) ∨ (active.filter (· ∈ collar)) = ∅ := by
    by_cases he : (active.filter (· ∈ collar)).Nonempty
    · obtain ⟨i,hi⟩ := he
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      exact Or.inl (nonneg.trans ((decr (Nat.succ_le_succ (last i ha))).trans (ratio i hb)))
    exact Or.inr (not_nonempty_iff_eq_empty.mp he)
  rcases hC with hC | hC
  · have h : (∑ i ∈ active.filter (· ∈ collar), s i * W (i+1)/4) ≤
        ∑ _i ∈ collar, δ * (C * W (q+1))/4 := by
      apply le_trans (b := ∑ _i ∈ active.filter (· ∈ collar), δ * (C * W (q+1))/4)
      · apply sum_le_sum
        intro i hi
        obtain ⟨ha,hb⟩ := mem_filter.mp hi
        have hp := nonneg.trans (decr (Nat.succ_le_succ (last i ha)))
        gcongr
        · exact small i hb
        · exact ratio i hb
      · apply sum_le_sum_of_subset_of_nonneg
        · exact fun i hi ↦ (mem_filter.mp hi).2
        · exact fun i _ _ ↦ div_nonneg (mul_nonneg hδ hC) (by norm_num)
    rw [sum_const,nsmul_eq_mul] at h
    linarith only [h, room, mul_le_mul_of_nonneg_right few nonneg]
  · rw [hC,sum_empty]
    linarith

end WeightedChains.DThree.SerialBudget
