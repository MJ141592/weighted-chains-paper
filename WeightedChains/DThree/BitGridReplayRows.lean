import WeightedChains.DThree.BitGridReplayWitness
import WeightedChains.DThree.SquareTenRows

/-! Row-wise, carry-free multiplication for the bit-count grid. -/
namespace WeightedChains.DThree.BitGridReplay

open Finset
open SquareTenRows (rowSum allIndices rowSum_eq allIndices_iff)

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def chooseFast (n j : ℕ) : ℕ :=
  if j ≤ n then n.factorial / (j.factorial * (n-j).factorial) else 0

theorem chooseFast_eq (n j : ℕ) : chooseFast n j = n.choose j := by
  by_cases hj : j ≤ n
  · simp [chooseFast, hj, Nat.choose_eq_factorial_div_factorial hj]
  · simp [chooseFast, hj, Nat.choose_eq_zero_of_lt (by omega : n < j)]

/-- Integer multiplier of the local marginal in each translated box. -/
def box (a b : ℕ) : ℕ :=
  if a ≤ 110 ∧ b ≤ 110 then
    numerator a b * chooseFast 110 a * chooseFast 110 b *
      (width ((351-2*a-b)%34) + width ((352-2*a-b)%34))
  else 0

theorem box_support (a b : ℕ) (outside : 110 < a ∨ 110 < b) : box a b = 0 := by
  simp only [box, if_neg (show ¬(a ≤ 110 ∧ b ≤ 110) by omega)]

theorem edge_pos (d h u : ℕ) : 0 < edge d h u ↔ validEdge d h u := by
  by_cases good : validEdge d h u <;> simp [edge, good]

private def localFast (i j : ℕ) := chooseFast 11 i * chooseFast 11 j * (common / width (2*i+j))

private theorem localFast_eq (i j : ℕ) : localFast i j = localPrice i j := by
  simp [localFast, localPrice, chooseFast_eq]

def radix : ℕ := 2^512

private def encodeRow (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  rowSum (fun b ↦ f b <<< (512*b)) n

private def massRow (f : ℕ → ℕ) (n : ℕ) : ℕ := rowSum f n

/-- A row of box convolution can be evaluated as twelve integer products. -/
private def rowProduct (h : ℕ) (encode : (ℕ → ℕ) → ℕ → ℕ) : ℕ :=
  rowSum (fun i ↦ if i ≤ h then encode (box (h-i)) 111 * encode (localFast i) 12 else 0) 12

private def digit (v u : ℕ) : ℕ := (v >>> (512*u)) % radix

private def signs (v h : ℕ) : Bool :=
  allIndices (fun u ↦
    let weight := scale * (chooseFast 121 h * chooseFast 121 u)
    let priced := digit v u + incident edge h u
    if central h u then weight == priced else Nat.blt weight priced) 122

/-- The mass bound prevents carries in the packed product. -/
def rowChecked (h : ℕ) : Bool :=
  Nat.blt (rowProduct h massRow) radix && signs (rowProduct h encodeRow) h

private def terms := ((range 12 ×ˢ range 111) ×ˢ range 12)

private def idx (x : (ℕ × ℕ) × ℕ) := x.1.2 + x.2

private def wt (h : ℕ) (x : (ℕ × ℕ) × ℕ) :=
  if x.1.1 ≤ h then box (h-x.1.1) x.1.2 * localPrice x.1.1 x.2 else 0

private theorem row_mass (h : ℕ) : rowProduct h massRow = ∑ x ∈ terms, wt h x := by
  simp only [rowProduct, massRow, rowSum_eq, terms, sum_product, wt]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ≤ h
  · simp only [hi, if_true, sum_mul, mul_sum, localFast_eq]
    exact sum_comm
  · simp [hi]

private theorem row_packed (h : ℕ) :
    rowProduct h encodeRow = FibreRadix.pack radix terms idx (wt h) := by
  simp only [rowProduct, encodeRow, rowSum_eq, terms, FibreRadix.pack, sum_product, idx, wt]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ≤ h
  · simp only [hi, if_true, sum_mul, mul_sum, localFast_eq, Nat.shiftLeft_eq_mul_pow]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro j _
    simp only [radix, ← pow_mul, pow_add]
    ring
  · simp [hi]

private theorem coefficient (h u : ℕ) :
    (∑ x ∈ terms.filter (fun x ↦ idx x = u), wt h x) = boxPrice box h u := by
  rw [sum_filter]
  simp only [terms, sum_product, idx, wt, boxPrice]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hi : i ≤ h
  · simp only [hi, true_and, if_true]
    by_cases hj : j ≤ u
    · rw [if_pos hj]
      by_cases hb : u - j < 111
      · rw [sum_eq_single_of_mem (u-j) (mem_range.mpr hb)]
        · simp [Nat.sub_add_cancel hj]
        · intro b _ ne
          exact if_neg (by omega)
      · rw [box_support _ _ (Or.inr (by omega)), zero_mul]
        apply sum_eq_zero
        intro b hb'
        exact if_neg (by have := mem_range.mp hb'; omega)
    · rw [if_neg hj]
      apply sum_eq_zero
      intro b _
      exact if_neg (by omega)
  · simp [hi]

/-- The integer row computes the stated finite double sum at every digit. -/
private theorem digit_eq (h u : ℕ) (bound : rowProduct h massRow < radix) :
    digit (rowProduct h encodeRow) u = boxPrice box h u := by
  rw [digit, Nat.shiftRight_eq_div_pow, show 2^(512*u) = radix^u by rw [radix, pow_mul],
    row_packed, FibreRadix.digit_pack terms idx (wt h) (by rwa [← row_mass]), coefficient]

theorem scored_of_rows (rows : ∀ h ≤ 121, rowChecked h = true) : Scored box edge := by
  intro h hh u hu
  have hr := rows h hh
  simp only [rowChecked, Bool.and_eq_true, Nat.blt_eq] at hr
  have hu' := (allIndices_iff ..).mp hr.2 u (by omega)
  simp only [digit_eq h u hr.1, chooseFast_eq] at hu'
  by_cases hc : central h u
  · rw [if_pos hc]
    exact beq_iff_eq.mp (by simpa only [hc, if_true] using hu')
  · rw [if_neg hc]
    exact Nat.blt_eq.mp (by simpa only [hc, if_false] using hu')

end WeightedChains.DThree.BitGridReplay
