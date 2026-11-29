import WeightedChains.DThree.Diagonal.Ranks

/-! Uniform adjacent-level comparison and the LYM inequality for the four-letter cube. -/

namespace WeightedChains.DThree.Diagonal

open WeightedChains.Cube Finset
open WeightedChains.DThree.Eventual (rank_insert)
noncomputable section

def avg {n : ℕ} (r : ℤ) (f : Cube n 3 → ℝ) : ℝ := total r f / size n r

theorem size_pos_of_word {n : ℕ} (x : Cube n 3) : 0 < size n (rank x) := by
  rw [card_size, Nat.cast_pos, card_pos]
  exact ⟨x,mem_rankLayer.mpr rfl⟩

theorem size_mul_avg {n : ℕ} (r : ℤ) (f : Cube n 3 → ℝ) : size n r * avg r f = total r f := by
  by_cases h : size n r = 0
  · have hne (x : Cube n 3) : (rank x : ℤ) ≠ r := fun e ↦ by
      have hp := size_pos_of_word x
      rw [e,h] at hp
      exact hp.false
    simp [h,total,hne]
  · unfold avg
    field_simp

theorem avg_mono {n : ℕ} {r : ℤ} {f g : Cube n 3 → ℝ}
    (h : ∀ x : Cube n 3, (rank x : ℤ) = r → f x ≤ g x) : avg r f ≤ avg r g := by
  apply div_le_div_of_nonneg_right _ (size_nonneg n r)
  unfold total
  exact sum_le_sum fun x _ ↦ by split_ifs with hx; exact h x hx; rfl

/-- In splitting off one digit, the row and column masses are products of
rank sizes. The upper-bidiagonal matrix encodes their monotone coupling. -/
private def flow (n : ℕ) (r : ℤ) : Fin 4 → Fin 4 → ℝ :=
  let u := size n (r+1)
  let a := size n r
  let b := size n (r-1)
  let c := size n (r-2)
  let d := size n (r-3)
  ![![u*(a+b+c+d), (a*a-u*b)+(a*b-u*c)+(a*c-u*d), 0, 0],
    ![0, u*(b+c+d)+a*d, (a*b-u*c)+(a*c-u*d)+(b*b-a*c)+(b*c-a*d), 0],
    ![0, 0, u*(c+d)+(a+b)*d, (a*c-u*d)+(b*c-a*d)+(c*c-b*d)],
    ![0, 0, 0, (u+a+b+c)*d]]

private theorem flow_nonneg (n : ℕ) (r : ℤ) (i j : Fin 4) : 0 ≤ flow n r i j := by
  have hs (p q : ℤ) (hp : p ≤ q) := sub_nonneg.mpr (size_cross n hp)
  have h1 := hs (r-1) r (by omega)
  have h2 := hs (r-2) r (by omega)
  have h3 := hs (r-3) r (by omega)
  have h4 := hs (r-2) (r-1) (by omega)
  have h5 := hs (r-3) (r-1) (by omega)
  have h6 := hs (r-3) (r-2) (by omega)
  have h0 := size_nonneg n r
  have hu := size_nonneg n (r+1)
  have hb := size_nonneg n (r-1)
  have hc := size_nonneg n (r-2)
  have hd := size_nonneg n (r-3)
  simp only [show r-1+1=r by omega, show r-2+1=r-1 by omega,
    show r-3+1=r-2 by omega] at h1 h2 h3 h4 h5 h6
  fin_cases i <;> fin_cases j <;> simp [flow] <;> first | positivity | linarith

private theorem flow_row (n : ℕ) (r : ℤ) (d : Fin 4) :
    ∑ j, flow n r d j = size n (r-d.val) * size (n+1) (r+1) := by
  fin_cases d <;> simp [flow,Fin.sum_univ_four,size_step] <;> ring_nf

private theorem flow_col (n : ℕ) (r : ℤ) (d : Fin 4) :
    ∑ i, flow n r i d = size n (r+1-d.val) * size (n+1) r := by
  fin_cases d <;> simp [flow,Fin.sum_univ_four,size_step] <;> ring_nf

private theorem flow_support {n : ℕ} {r : ℤ} {i j : Fin 4} (h : 0 < flow n r i j) :
    j = i ∨ (j.val : ℕ) = i.val+1 := by
  fin_cases i <;> fin_cases j <;> simp_all [flow]

private theorem insert_mono {n : ℕ} (d : Fin 4) {x y : Cube n 3} (h : x ≤ y) :
    (0 : Fin (n+1)).insertNth (α := fun _ ↦ Fin 4) d x ≤ (0 : Fin (n+1)).insertNth (α := fun _ ↦ Fin 4) d y := by
  intro j
  refine Fin.succAboveCases 0 ?_ (fun t ↦ ?_) j
  · simp
  · simpa using h t

/-- A coupling-free formulation of normalized matching. The comparison only
has to hold on comparable pairs at the specified adjacent ranks. -/
theorem avg_adjacent (n : ℕ) (r : ℤ) (f g : Cube n 3 → ℝ)
    (hp : 0 < size n r) (hq : 0 < size n (r+1))
    (h : ∀ x y : Cube n 3, (rank x : ℤ) = r → (rank y : ℤ) = r+1 → x ≤ y → f x ≤ g y) :
    avg r f ≤ avg (r+1) g := by
  induction n generalizing r with
  | zero =>
    simp only [size_zero] at hp hq
    split_ifs at hp hq <;> norm_num at *; omega
  | succ n ih =>
    let ins (d : Fin 4) (x : Cube n 3) := (0 : Fin (n+1)).insertNth (α := fun _ ↦ Fin 4) d x
    let F (d : Fin 4) := avg (r-d.val) (f ∘ ins d)
    let G (d : Fin 4) := avg (r+1-d.val) (g ∘ ins d)
    have point (i j : Fin 4) : flow n r i j * F i ≤ flow n r i j * G j := by
      rcases (flow_nonneg n r i j).eq_or_lt with he | hpos
      · rw [← he,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ hpos.le
      rcases flow_support hpos with hsame | hij
      · subst j
        have hr := single_le_sum (s := univ) (fun j _ ↦ flow_nonneg n r i j) (mem_univ i)
        have hc := single_le_sum (s := univ) (fun j _ ↦ flow_nonneg n r j i) (mem_univ i)
        rw [flow_row] at hr
        rw [flow_col] at hc
        have hrp := (mul_pos_iff_of_pos_right hq).mp (hpos.trans_le hr)
        have hcp := (mul_pos_iff_of_pos_right hp).mp (hpos.trans_le hc)
        have he : r+1-i.val = r-i.val+1 := by omega
        dsimp [F,G]
        rw [he] at hcp ⊢
        apply ih _ _ _ hrp hcp
        intro x y hx hy hxy
        apply h (ins i x) (ins i y) _ _ (insert_mono i hxy)
        all_goals dsimp [ins]; rw [rank_insert,Nat.cast_add]; omega
      · dsimp [F,G]
        have he : r+1-j.val = r-i.val := by omega
        rw [he]
        apply avg_mono
        intro x hx
        apply h (ins i x) (ins j x)
        · dsimp [ins]; rw [rank_insert,Nat.cast_add]; omega
        · dsimp [ins]; rw [rank_insert,Nat.cast_add]; omega
        · intro t
          refine Fin.succAboveCases 0 ?_ (fun b ↦ ?_) t
          · have hij' : i ≤ j := by change i.val ≤ j.val; omega
            simpa [ins] using hij'
          · simp [ins]
    have inc := sum_le_sum (s := (univ : Finset (Fin 4))) fun i _ ↦
      sum_le_sum (s := (univ : Finset (Fin 4))) fun j _ ↦ point i j
    have lhs : (∑ i, ∑ j, flow n r i j * F i) = total r f * size (n+1) (r+1) := by
      simp_rw [← sum_mul,flow_row, mul_right_comm (size n _) _ (F _),F,size_mul_avg]
      rw [← sum_mul,total_split 0]
      rfl
    have rhs : (∑ i, ∑ j, flow n r i j * G j) = total (r+1) g * size (n+1) r := by
      rw [sum_comm]
      simp_rw [← sum_mul,flow_col,mul_right_comm (size n _) _ (G _),G,size_mul_avg]
      rw [← sum_mul,total_split 0]
      rfl
    rw [lhs,rhs] at inc
    exact (div_le_div_iff₀ hp hq).mpr inc

end
end WeightedChains.DThree.Diagonal
