import WeightedChains.DThree.PathPolynomial.Check

/-! Exact integer checks in the Lean kernel. -/

namespace WeightedChains.DThree.PathPolynomial

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem dim2 : check 2 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim3 : check 3 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim4 : check 4 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim5 : check 5 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim6 : check 6 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim7 : check 7 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim8 : check 8 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim9 : check 9 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim10 : check 10 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim11 : check 11 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim12 : check 12 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim13 : check 13 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim14 : check 14 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim15 : check 15 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim16 : check 16 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim17 : check 17 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim18 : check 18 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim19 : check 19 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim20 : check 20 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim21 : check 21 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim22 : check 22 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim23 : check 23 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim24 : check 24 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim25 : check 25 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl
private theorem dim26 : check 26 = true := by apply check_of_rows; intro a; fin_cases a <;> as_aux_lemma => rfl

theorem verified (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 26) : check n = true := by
  interval_cases n
  · exact dim2
  · exact dim3
  · exact dim4
  · exact dim5
  · exact dim6
  · exact dim7
  · exact dim8
  · exact dim9
  · exact dim10
  · exact dim11
  · exact dim12
  · exact dim13
  · exact dim14
  · exact dim15
  · exact dim16
  · exact dim17
  · exact dim18
  · exact dim19
  · exact dim20
  · exact dim21
  · exact dim22
  · exact dim23
  · exact dim24
  · exact dim25
  · exact dim26

end WeightedChains.DThree.PathPolynomial
