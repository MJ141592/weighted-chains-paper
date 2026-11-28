import WeightedChains.DThree.Eventual.Packing

/-! Every coordinate line lies in a full test in its k-dimensional block. -/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset

noncomputable section

def rowPoint {l : ℕ} (u : Word l) (d : Digit) : Word (l+1) := Fin.cons d u

private theorem row_mono {l : ℕ} (u : Word l) : Monotone (rowPoint u) := by
  intro d e h i
  exact Fin.cases (by simpa [rowPoint] using h) (fun j ↦ by simp [rowPoint]) i

theorem test_line {l : ℕ} (u : Word l) : ∃ T, Test (l+1) T ∧ ∀ d, rowPoint u d ∈ T := by
  let R := univ.image (rowPoint u)
  have hrank (d : Digit) : rank (rowPoint u d) = d.val + rank u := by simp [rank, rowPoint, Fin.sum_univ_succ]
  have hR : IntervalPath (rowPoint u 0) (rowPoint u 3) R := by
    constructor
    · intro x hx
      obtain ⟨d,_,rfl⟩ := mem_image.mp hx
      exact ⟨row_mono u (Fin.zero_le _),row_mono u (Fin.le_last d)⟩
    · intro x hx y hy
      obtain ⟨d,_,rfl⟩ := mem_image.mp hx
      obtain ⟨e,_,rfl⟩ := mem_image.mp hy
      exact (le_total d e).imp (fun h ↦ row_mono u h) (fun h ↦ row_mono u h)
    · intro s ha hb
      rw [hrank] at ha hb
      let d : Digit := ⟨s-rank u,by norm_num at ha hb; omega⟩
      exact ⟨_,mem_image_of_mem _ (mem_univ d),by rw [hrank]; dsimp [d]; omega⟩
  obtain ⟨P,hP⟩ := interval_path (⊥ : Word (l+1)) (rowPoint u 0) bot_le
  obtain ⟨Q,hQ⟩ := interval_path (rowPoint u 3) (⊤ : Word (l+1)) le_top
  have hfull := (hP.join hR bot_le (row_mono u (Fin.zero_le 3))).join hQ bot_le le_top
  exact ⟨_,hfull.full_test,fun d ↦ mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ d)))⟩

theorem sum_rows {l : ℕ} (G : Word (l+1) → ℝ) : ∑ x, G x = ∑ u, ∑ d, G (rowPoint u d) := by
  let e := Fin.consEquiv (fun _ : Fin (l+1) ↦ Digit)
  rw [← e.sum_comp G, Fintype.sum_prod_type, sum_comm]
  rfl

theorem row_le_test {l : ℕ} (G : Word (l+1) → ℝ) (hg : ∀ x, 0 ≤ G x) {T : Finset (Word (l+1))}
    (u : Word l) (ht : ∀ d, rowPoint u d ∈ T) : ∑ d, G (rowPoint u d) ≤ ∑ x ∈ T, G x := by
  let e : Digit ↪ Word (l+1) := ⟨rowPoint u,fun _ _ h ↦ by simpa [rowPoint] using congrFun h 0⟩
  have hle : univ.map e ⊆ T := by
    intro x hx
    obtain ⟨d,_,rfl⟩ := mem_map.mp hx
    exact ht d
  have h := sum_le_sum_of_subset_of_nonneg (f := G) hle (fun x _ _ ↦ hg x)
  have he (d : Digit) : e d = rowPoint u d := rfl
  simpa only [sum_map, he] using h

/-- A row containing the most positive mass is covered by a single test. -/
theorem cover_rows (l : ℕ) : Cover (l+1) (ratio l) := by
  refine ⟨(cover_ratio l).1, ?_⟩
  intro G hG
  let row (u : Word l) := ∑ d, G (rowPoint u d)
  obtain ⟨u,_,hu⟩ := exists_max_image univ row univ_nonempty
  obtain ⟨T,hT,ht⟩ := test_line u
  have htotal : ∑ x, G x ≤ (4:ℝ)^l * row u := by
    rw [sum_rows]
    simpa [row] using sum_le_sum hu
  have hquot := (div_le_iff₀ (by positivity : (0:ℝ)<4^l)).mpr
    (by linarith : ∑ x, G x ≤ row u * 4^l)
  have hrow : row u ≤ ∑ x ∈ T, G x := row_le_test G hG u ht
  have hpart := T.sum_compl_add_sum G
  refine ⟨T,hT,?_⟩
  rw [ratio, sub_mul, one_mul, one_div_mul_eq_div]
  linarith

end
end WeightedChains.DThree.Eventual
