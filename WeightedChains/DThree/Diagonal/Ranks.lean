import WeightedChains.DThree.Eventual.Blocks
import WeightedChains.DThree.MiddleRigidity

/-! Ordinary rank sizes, including the zero extension to all integer indices. -/

namespace WeightedChains.DThree.Diagonal

open WeightedChains.Cube Finset
open WeightedChains.DThree.Eventual (rank_insert)
noncomputable section

def total {n : ℕ} (r : ℤ) (f : Cube n 3 → ℝ) : ℝ :=
  ∑ x, if (rank x : ℤ) = r then f x else 0

def size (n : ℕ) (r : ℤ) : ℝ := total (n := n) r (fun _ ↦ 1)

theorem size_nonneg (n : ℕ) (r : ℤ) : 0 ≤ size n r := by
  unfold size total
  exact sum_nonneg fun x _ ↦ by split <;> norm_num

theorem total_split {n : ℕ} (i : Fin (n+1)) (r : ℤ) (f : Cube (n+1) 3 → ℝ) :
    total r f = ∑ d : Fin 4, total (r-d.val) (fun x ↦ f (i.insertNth d x)) := by
  unfold total
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) ↦ Fin 4) i
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro x _
  change (if (rank (i.insertNth d x) : ℤ) = r then _ else _) = _
  rw [rank_insert, Nat.cast_add]
  congr 1
  apply propext
  omega

theorem size_step (n : ℕ) (r : ℤ) :
    size (n+1) r = size n r + size n (r-1) + size n (r-2) + size n (r-3) := by
  rw [size,total_split 0]
  change (∑ d : Fin 4, size n (r-d.val)) = _
  rw [Fin.sum_univ_four]
  norm_num

theorem size_symm (n : ℕ) (r : ℤ) : size n (3*(n:ℤ)-r) = size n r := by
  unfold size total
  rw [← (reflectEquiv n 3).sum_comp (fun x ↦ if (rank x : ℤ) = 3*(n:ℤ)-r then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro x _
  change (if ((rank (reflect x) : ℕ) : ℤ) = _ then _ else _) = _
  rw [rank_reflect,Nat.cast_sub (rank_le x),Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  apply propext
  omega

theorem card_size (n r : ℕ) : size n r = (rankLayer n r).card := by
  simp [size,total,rankLayer]

theorem size_zero (r : ℤ) : size 0 r = if r = 0 then 1 else 0 := by
  simp [size,total,rank,eq_comm]

/-- The ratio inequalities for a zero-extended log-concave sequence. -/
theorem size_cross (n : ℕ) {a b : ℤ} (hab : a ≤ b) :
    size n a * size n (b+1) ≤ size n (a+1) * size n b := by
  induction n generalizing a b with
  | zero =>
    simp only [size_zero]
    split_ifs <;> norm_num <;> omega
  | succ n ih =>
    let f := size n
    have cross (p q : ℤ) (h : p ≤ q) : 0 ≤ f (p+1)*f q - f p*f (q+1) := sub_nonneg.mpr (ih h)
    simp only [size_step]
    change (f a + f (a-1) + f (a-2) + f (a-3)) *
      (f (b+1) + f (b+1-1) + f (b+1-2) + f (b+1-3)) ≤
      (f (a+1) + f (a+1-1) + f (a+1-2) + f (a+1-3)) *
      (f b + f (b-1) + f (b-2) + f (b-3))
    rcases eq_or_lt_of_le hab with h | h
    · subst b; ring_nf; rfl
    by_cases near₁ : b = a+1
    · subst b
      have h1 := cross (a-3) (a-2) (by omega)
      have h2 := cross (a-3) (a-1) (by omega)
      have h3 := cross (a-3) a (by omega)
      have h4 := cross (a-3) (a+1) (by omega)
      have h5 := cross (a-2) (a+1) (by omega)
      have h6 := cross (a-1) (a+1) (by omega)
      have h7 := cross a (a+1) (by omega)
      ring_nf at *
      linarith only [h1,h2,h3,h4,h5,h6,h7]
    by_cases near₂ : b = a+2
    · subst b
      have h1 := cross (a-3) (a-1) (by omega)
      have h2 := cross (a-3) a (by omega)
      have h3 := cross (a-3) (a+1) (by omega)
      have h4 := cross (a-3) (a+2) (by omega)
      have h5 := cross (a-2) (a-1) (by omega)
      have h6 := cross (a-2) a (by omega)
      have h7 := cross (a-2) (a+1) (by omega)
      have h8 := cross (a-2) (a+2) (by omega)
      have h9 := cross (a-1) (a+1) (by omega)
      have h10 := cross (a-1) (a+2) (by omega)
      have h11 := cross a (a+1) (by omega)
      have h12 := cross a (a+2) (by omega)
      ring_nf at *
      linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    have far : ∀ i ∈ range 4, ∀ j ∈ range 4,
        0 ≤ f ((a-i)+1)*f (b-j) - f (a-i)*f ((b-j)+1) := by
      intro i hi j hj
      apply cross
      simp only [mem_range] at hi hj
      omega
    have all := sum_nonneg (s := range 4) fun i hi ↦ sum_nonneg (far i hi)
    simp only [sum_range_succ,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero] at all
    ring_nf at all ⊢
    linarith only [all]

theorem size_up (n : ℕ) (r : ℤ) (hr : 2*r < 3*(n:ℤ)) : size n r ≤ size n (r+1) := by
  have hc := size_cross n (a := r) (b := 3*(n:ℤ)-(r+1)) (by omega)
  rw [show 3*(n:ℤ)-(r+1)+1 = 3*(n:ℤ)-r by omega, size_symm, size_symm] at hc
  nlinarith only [hc,size_nonneg n r,size_nonneg n (r+1)]

end
end WeightedChains.DThree.Diagonal
