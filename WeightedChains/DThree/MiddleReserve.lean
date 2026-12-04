import WeightedChains.DThree.Diagonal.Band
import Mathlib

/-! A quantitative reserve for the coupling between the tied central ranks.
The four-column transport below describes the residual after each unit edge
is assigned weight proportional to its digit transition. -/

namespace WeightedChains.DThree.MiddleReserve

open Finset WeightedChains.Cube WeightedChains.DThree.Diagonal

/-- Counting the incidences between consecutive ranks gives an elementary
uniform bound on the ratio of their widths. -/
theorem adjacent_width (n : ℕ) (s : ℤ) :
    (s : ℝ) * size n s ≤ 3 * n * size n (s - 1) := by
  cases n with
  | zero =>
    rw [size_zero, size_zero]
    split_ifs <;> simp_all
  | succ n =>
    let digit (i : Fin (n+1)) (x : Cube (n+1) 3) : ℝ := (x i).val
    have single (i : Fin (n+1)) : total s (digit i) ≤ 3 * size (n+1) (s-1) := by
      rw [total_split i, size_step]
      have mass (j : Fin 4) :
          total (s-j.val) (fun x : Cube n 3 ↦ digit i (i.insertNth j x)) =
          (j.val : ℝ) * size n (s-j.val) := by
        unfold size total
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        split_ifs <;> simp [digit]
      simp_rw [mass]
      rw [Fin.sum_univ_four]
      norm_num
      have h₁ := size_nonneg n (s-1)
      have h₂ := size_nonneg n (s-2)
      have h₄ := size_nonneg n (s-4)
      ring_nf at h₁ h₂ h₄ ⊢
      linarith only [h₁,h₂,h₄]
    have combine : ∑ i, total s (digit i) = (s : ℝ) * size (n+1) s := by
      unfold size total
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro x _
      split_ifs with hx
      · simp only [digit, ← Nat.cast_sum, mul_one]
        change (x.rank : ℝ) = (s : ℝ)
        exact_mod_cast hx
      · simp
    have all := sum_le_sum (s := univ) fun i _ ↦ single i
    rw [combine] at all
    simpa [mul_assoc, mul_left_comm, mul_comm] using all

/-- The outer-to-inner width comparison needed on the even-dimensional
complement of a distinguished coordinate. -/
theorem middle_width {m : ℕ} (hm : 2 ≤ m) :
    2 * size (2*m) (3*(m:ℤ)-1) ≤ 5 * size (2*m) (3*(m:ℤ)-2) := by
  let u := size (2*m) (3*(m:ℤ)-1)
  let v := size (2*m) (3*(m:ℤ)-2)
  have b := adjacent_width (2*m) (3*(m:ℤ)-1)
  rw [show 3*(m:ℤ)-1-1 = 3*(m:ℤ)-2 by omega] at b
  push_cast at b
  change 2*u ≤ 5*v
  have h : (3*(m:ℝ)-1)*u ≤ 6*m*v := by dsimp [u,v]; linarith only [b]
  have hp : 0 < (m:ℝ) := by positivity
  have lower : 12 * m ≤ 5 * (3*(m:ℝ)-1) := by exact_mod_cast (by omega : 12*m ≤ 5*(3*(m:ℤ)-1))
  have uu : 0 ≤ u := size_nonneg ..
  nlinarith only [h, mul_le_mul_of_nonneg_right lower uu, hp]

/-- A middle vertex with inventory (a,b,c,d) has the following unreserved
mass, written as a sum of one-coordinate contributions. -/
theorem reserve_inventory (a b c d n : ℝ) (hn : n ≠ 0)
    (count : a+b+c+d = n) (middle : 3*a+b-c-3*d=1) :
    1 - (3*a+4*b+3*c)/(8*n) =
      ((a+d)*(13*n-1)+(b+c)*(9*n-1))/(16*n^2) := by
  field_simp
  nlinarith [congrArg (fun x : ℝ ↦ x*n) count, congrArg (fun x : ℝ ↦ x*n) middle]

/-- The four diagonal and three upper-diagonal masses in a transport of
(pu,qW,qu,pv) to its reversed profile. -/
def transport (p q W u v : ℝ) : Fin 4 → Fin 4 → ℝ :=
  let A := p*(u-v)
  let B := A+q*(W-u)
  ![![p*u-A,A,0,0], ![0,q*W-B,B,0], ![0,0,q*u-A,A], ![0,0,0,p*v]]

theorem transport_feasible (p q W u v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hv : 0 ≤ v) (hu : v ≤ u) (hW : u ≤ W) (hcap : p*(u-v) ≤ q*u) :
    (∀ i j, 0 ≤ transport p q W u v i j) ∧
    (∀ i, (∑ j, transport p q W u v i j) = ![p*u,q*W,q*u,p*v] i) ∧
    (∀ j, (∑ i, transport p q W u v i j) = ![p*v,q*u,q*W,p*u] j) ∧
    (∀ i j, 0 < transport p q W u v i j → j = i ∨ j.val = i.val+1) := by
  have A := mul_nonneg hp (sub_nonneg.mpr hu)
  have B := mul_nonneg hq (sub_nonneg.mpr hW)
  have C := mul_nonneg hp hv
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [transport] <;> linarith
  · intro i
    fin_cases i <;> simp [transport, Fin.sum_univ_four]
  · intro j
    fin_cases j <;> simp [transport, Fin.sum_univ_four] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [transport]

/-- Nonnegative residual transfer for the actual middle widths of the
four-letter cube with one distinguished coordinate. The common scale
$16n^2$ has been cleared. -/
theorem middle_transport {m : ℕ} (hm : 2 ≤ m) :
    let n : ℝ := 2*m+1
    let p := 13*n-1
    let q := 9*n-1
    let W := size (2*m) (3*(m:ℤ))
    let u := size (2*m) (3*(m:ℤ)-1)
    let v := size (2*m) (3*(m:ℤ)-2)
    ∃ T : Fin 4 → Fin 4 → ℝ,
      (∀ i j, 0 ≤ T i j) ∧
      (∀ i, (∑ j, T i j) = ![p*u,q*W,q*u,p*v] i) ∧
      (∀ j, (∑ i, T i j) = ![p*v,q*u,q*W,p*u] j) ∧
      (∀ i j, 0 < T i j → j = i ∨ j.val = i.val+1) := by
  let n : ℝ := 2*m+1
  let p := 13*n-1
  let q := 9*n-1
  let W := size (2*m) (3*(m:ℤ))
  let u := size (2*m) (3*(m:ℤ)-1)
  let v := size (2*m) (3*(m:ℤ)-2)
  refine ⟨transport p q W u v, transport_feasible _ _ _ _ _ ?_ ?_ (size_nonneg ..) ?_ ?_ ?_⟩
  · dsimp [p,n]; linarith [Nat.cast_nonneg (α := ℝ) m]
  · dsimp [q,n]; linarith [Nat.cast_nonneg (α := ℝ) m]
  · have h := size_up (2*m) (3*(m:ℤ)-2) (by push_cast; omega)
    simpa [u,v,show 3*(m:ℤ)-2+1 = 3*(m:ℤ)-1 by omega] using h
  · have h := size_up (2*m) (3*(m:ℤ)-1) (by push_cast; omega)
    simpa [u,W] using h
  · have mid : 2*u ≤ 5*v := middle_width hm
    have hp : 0 ≤ p := by dsimp [p,n]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have pq : 3*p ≤ 5*q := by dsimp [p,q,n]; linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith only [mul_le_mul_of_nonneg_right pq (size_nonneg (2*m) (3*(m:ℤ)-1) : 0 ≤ u),
      mul_le_mul_of_nonneg_left mid hp]


/-- Undivided residual mass in one designated coordinate. -/
def digitWeight (m : ℕ) (d : Fin 4) : ℝ :=
  let p := 13*(2*(m:ℝ)+1)-1
  let q := 9*(2*(m:ℝ)+1)-1
  ![p,q,q,p] d

private theorem weighted_split {n : ℕ} (i : Fin (n+1)) (r : ℤ) (w : Fin 4 → ℝ)
    (f : Cube (n+1) 3 → ℝ) :
    total r (fun x ↦ w (x i) * f x) =
    ∑ j, w j * (size n (r-j.val) * avg (r-j.val) (fun z ↦ f (i.insertNth j z))) := by
  rw [total_split i]
  apply sum_congr rfl
  intro j _
  rw [size_mul_avg]
  unfold total
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp

/-- The actual labelled marginal inequality for a single distinguished digit:
any functions ordered on the unit edges stay ordered in total after weighting
outer and inner digits by the required residual masses. -/
theorem labelled_digit_comparison {m : ℕ} (hm : 2 ≤ m) (i : Fin (2*m+1))
    (f g : Cube (2*m+1) 3 → ℝ)
    (h : ∀ x y, x.rank = 3*m+1 → y.rank = 3*m+2 → x ≤ y → f x ≤ g y) :
    total (3*(m:ℤ)+1) (fun x ↦ digitWeight m (x i) * f x) ≤
    total (3*(m:ℤ)+2) (fun x ↦ digitWeight m (x i) * g x) := by
  let r : ℤ := 3*m+1
  let ins (j : Fin 4) (z : Cube (2*m) 3) : Cube (2*m+1) 3 := i.insertNth j z
  let A (j : Fin 4) := avg (r-j.val) (f ∘ ins j)
  let B (j : Fin 4) := avg (r+1-j.val) (g ∘ ins j)
  rcases middle_transport hm with ⟨T,nonneg,row,col,support⟩
  have sym (z : ℤ) : size (2*m) (3*(m:ℤ)+z) = size (2*m) (3*(m:ℤ)-z) := by
    rw [← size_symm (2*m) (3*(m:ℤ)-z)]
    congr 1
    push_cast
    ring
  have rows (j : Fin 4) : (∑ l, T j l) = digitWeight m j * size (2*m) (r-j.val) := by
    rw [row]
    fin_cases j <;> apply congrArg (HMul.hMul (_ : ℝ))
    · simpa [r] using (sym 1).symm
    all_goals (congr 1; norm_num [r] <;> ring)
  have cols (j : Fin 4) : (∑ l, T l j) = digitWeight m j * size (2*m) (r+1-j.val) := by
    rw [col]
    fin_cases j <;> apply congrArg (HMul.hMul (_ : ℝ))
    · convert (sym 2).symm using 2; norm_num [r]; ring
    · simpa [r] using (sym 1).symm
    all_goals (congr 1; norm_num [r]; ring)
  have pos {s : ℤ} (hs : 0 ≤ s) (ht : s ≤ 6*m) : 0 < size (2*m) s := by
    rw [← Int.toNat_of_nonneg hs]
    apply size_pos
    omega
  have order {j l : Fin 4} (hjl : j ≤ l) {x y : Cube (2*m) 3} (hxy : x ≤ y) :
      ins j x ≤ ins l y := by
    intro t
    refine Fin.succAboveCases i ?_ (fun b ↦ ?_) t
    · simpa [ins] using hjl
    · simpa [ins] using hxy b
  have pair (j l : Fin 4) : T j l * A j ≤ T j l * B l := by
    rcases (nonneg j l).eq_or_lt with eq | hp
    · rw [← eq, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rcases support j l hp with hs | hl
    · subst l
      dsimp [A,B]
      rw [show r+1-j.val = r-j.val+1 by omega]
      apply avg_adjacent
      · exact pos (by dsimp [r]; omega) (by dsimp [r]; omega)
      · exact pos (by dsimp [r]; omega) (by dsimp [r]; omega)
      intro x y hx hy hxy
      apply h (ins j x) (ins j y) _ _ (order le_rfl hxy)
      all_goals dsimp [ins]; rw [WeightedChains.DThree.Eventual.rank_insert]; dsimp [r] at *; omega
    · dsimp [A,B]
      rw [show r+1-l.val = r-j.val by omega]
      apply avg_mono
      intro x hx
      apply h (ins j x) (ins l x) _ _ (order (Fin.le_def.mpr (by omega)) le_rfl)
      all_goals dsimp [ins]; rw [WeightedChains.DThree.Eventual.rank_insert]; dsimp [r] at *; omega
  have all := sum_le_sum (s := univ) (fun j _ ↦ sum_le_sum (s := univ) (fun l _ ↦ pair j l))
  conv_rhs at all => rw [sum_comm]
  simp_rw [← sum_mul] at all
  simp_rw [rows,cols] at all
  rw [show 3*(m:ℤ)+2 = r+1 by dsimp [r]; ring, weighted_split,weighted_split]
  change (∑ j, digitWeight m j * (size (2*m) (r-j.val) * A j)) ≤
    ∑ l, digitWeight m l * (size (2*m) (r+1-l.val) * B l)
  simpa only [mul_assoc] using all

private theorem total_sum_digits {n : ℕ} (r : ℤ) (w : Fin 4 → ℝ) (f : Cube n 3 → ℝ) :
    (∑ i, total r (fun x ↦ w (x i) * f x)) =
      total r (fun x ↦ (∑ i, w (x i)) * f x) := by
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp [sum_mul]

/-- Summed over all distinguished coordinates, the explicit residual
marginals satisfy every dual inequality for fractional matching
between the actual two tied middle ranks. -/
theorem labelled_residual_comparison {m : ℕ} (hm : 2 ≤ m)
    (f g : Cube (2*m+1) 3 → ℝ)
    (h : ∀ x y, x.rank = 3*m+1 → y.rank = 3*m+2 → x ≤ y → f x ≤ g y) :
    total (3*(m:ℤ)+1) (fun x ↦ (∑ i, digitWeight m (x i)) * f x) ≤
    total (3*(m:ℤ)+2) (fun y ↦ (∑ i, digitWeight m (y i)) * g y) := by
  rw [← total_sum_digits, ← total_sum_digits]
  exact sum_le_sum (fun i _ ↦ labelled_digit_comparison hm i f g h)

end WeightedChains.DThree.MiddleReserve
