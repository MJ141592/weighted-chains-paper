import WeightedChains.DThree.PathPolynomial.Local
import WeightedChains.DThree.PathPolynomial.Fractional

/-! Sharp square-path covers and the equality case. -/

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

abbrev Mass := Counts → Fin 5 → ℕ

def charges (w : Mass) (z : Counts) (a b : Digit) : ℕ :=
  ∑ t, incidence t (a,b) * w z t

private theorem charge_paths (w : Mass) (z : Counts) (u : Cell) :
    charges w z u.1 u.2 =
      ∑ p ∈ paths.toFinset, if u ∈ cells p then copies (pattern p) * w z (pattern p) else 0 := by
  simp only [charges,incidence,sum_mul,Prod.mk.eta]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases hu : u ∈ cells p <;> simp [hu,ite_mul]

def pathSum {m : ℕ} (g : Word (m+2) → ℝ) (i : Fin (m+2)) (j : Fin (m+1))
    (z : Word m) (p : Choice) : ℝ := ∑ u ∈ (cells p).toFinset, g (grid i j z u)

private theorem local_sum {m : ℕ} (w : Mass) (g : Word (m+2) → ℝ) (i j z) :
    ∑ a, ∑ b, (charges w (typeOf z) a b : ℝ) * g (square i j z a b) =
      ∑ p ∈ paths.toFinset, ((copies (pattern p) * w (typeOf z) (pattern p) : ℕ) : ℝ) *
        pathSum g i j z p := by
  trans ∑ u : Cell, (charges w (typeOf z) u.1 u.2 : ℝ) * g (grid i j z u)
  · exact (Fintype.sum_prod_type (fun u : Cell ↦ (charges w (typeOf z) u.1 u.2 : ℝ) * g (grid i j z u))).symm
  simp_rw [charge_paths,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [pathSum,mul_sum]
  simp [ite_mul]
  rw [← sum_filter]
  congr 1
  ext u
  simp

def term {m : ℕ} (w : Mass) (g : Word (m+2) → ℝ) (i : Fin (m+2)) (j : Fin (m+1)) (z : Word m) (p : Choice) : ℝ :=
  ((copies (pattern p) * w (typeOf z) (pattern p) : ℕ) : ℝ) * pathSum g i j z p

theorem score_expansion {m : ℕ} (w : Mass) (g : Word (m+2) → ℝ) :
    ∑ x, (score (charges w) (typeOf x) : ℝ) * g x =
      ∑ i, ∑ j, ∑ z, ∑ p ∈ paths.toFinset, term w g i j z p := by
  rw [sum_score_eq]
  simp only [local_sum,term]

private theorem term_nonpos {m : ℕ} (w : Mass) (g : Word (m+2) → ℝ)
    (hg : Admissible 2 g) (i j z) {p : Choice} (hp : p ∈ paths.toFinset) :
    term w g i j z p ≤ 0 := by
  have h := hg _ (grid_test i j z (path_test (List.mem_toFinset.mp hp)))
  rw [sum_map] at h
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h

theorem score_nonpos {m : ℕ} (w : Mass) (g : Word (m+2) → ℝ) (hg : Admissible 2 g) :
    ∑ x, (score (charges w) (typeOf x) : ℝ) * g x ≤ 0 := by
  rw [score_expansion]
  exact sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ sum_nonpos fun z _ ↦ sum_nonpos (fun _ hp ↦
    term_nonpos w g hg i j z hp)

private theorem at_zero {α : Type*} [Fintype α] {f : α → ℝ}
    (h : ∀ x, f x ≤ 0) (e : ∑ x, f x = 0) (x : α) : f x = 0 :=
  (sum_eq_zero_iff_of_nonpos (fun y _ ↦ h y)).mp e x (mem_univ x)

theorem tight_tests {m : ℕ} (w : Mass) (hw : ∀ z t, 0 < w z t)
    (g : Word (m+2) → ℝ) (hg : Admissible 2 g) (he : ∑ x, (score (charges w) (typeOf x) : ℝ) * g x = 0)
    {T : Finset (Word (m+2))} (hT : Test 2 T) : ∑ x ∈ T, g x = 0 := by
  obtain ⟨i,j,z,S,hS,rfl⟩ := test_in_square hT
  obtain ⟨p,hp,rfl⟩ := square_path hS
  rw [sum_map]
  change pathSum g i j z p = 0
  rw [score_expansion] at he
  have hP i j z := fun p hp ↦ term_nonpos w g hg i j z (p := p) hp
  have hZ i j z := sum_nonpos (hP i j z)
  have hJ i j := sum_nonpos (s := univ) fun z _ ↦ hZ i j z
  have hI i := sum_nonpos (s := univ) fun j _ ↦ hJ i j
  have e := at_zero (hZ i j) (at_zero (hJ i) (at_zero hI he i) j) z
  have ep := (sum_eq_zero_iff_of_nonpos (hP i j z)).mp e p (List.mem_toFinset.mpr hp)
  have hc : ∀ c, 0 < copies c := by intro c; fin_cases c <;> norm_num [copies]
  exact (mul_eq_zero.mp ep).resolve_left (by exact_mod_cast (Nat.mul_pos (hc _) (hw _ _)).ne')

/-- If the lower candidate has the minimum coverage, any competitive family hits every test. -/
theorem tight_of_cover {m : ℕ} (w : Mass) (hw : ∀ z t, 0 < w z t) (D : ℕ)
    (r : Phase 2) (hl : ∀ x : Word (m+2), D ≤ score (charges w) (typeOf x))
    (he : ∀ x : Word (m+2), phase 2 x = r → score (charges w) (typeOf x) = D)
    (B : Finset (Word (m+2))) (hB : KSeparated (B : Set (Word (m+2))) 2) (hs : (family (m+2) 2 r).card ≤ B.card) :
    Hits 2 B ∧ ∀ x ∈ B, score (charges w) (typeOf x) = D := by
  let g := excess B 2 r
  have hg := excess_admissible hB r
  have hp (x : Word (m+2)) : (D:ℝ)*g x ≤ (score (charges w) (typeOf x) : ℝ) * g x := by
    by_cases h : phase 2 x = r
    · rw [he x h]
    · apply mul_le_mul_of_nonneg_right (by exact_mod_cast hl x)
      simp [g,excess,mark,h]; split <;> norm_num
  have hn : 0 ≤ ∑ x, g x := by rw [show g = excess B 2 r from rfl,excess_total]; exact sub_nonneg.mpr (by exact_mod_cast hs)
  have ht := (mul_nonneg (Nat.cast_nonneg D : 0 ≤ (D:ℝ)) hn)
  rw [mul_sum] at ht
  have ez := le_antisymm (score_nonpos w g hg) (ht.trans (sum_le_sum (fun x _ ↦ hp x)))
  constructor
  · intro T hT
    have e := tight_tests w hw g hg ez hT
    change ∑ x ∈ T, excess B 2 r x = 0 at e
    simp only [excess,sum_sub_distrib,sum_mark,hT.card_family r,Nat.cast_one,sub_eq_zero] at e
    exact_mod_cast e
  · intro x hx
    by_cases h : phase 2 x = r
    · exact he x h
    have neg (y : Word (m+2)) :
        (D:ℝ)*g y - score (charges w) (typeOf y)*g y ≤ 0 := sub_nonpos.mpr (hp y)
    have hsum : ∑ y, ((D:ℝ)*g y - score (charges w) (typeOf y)*g y) = 0 := by
      rw [sum_sub_distrib,ez,sub_zero]
      exact le_antisymm (ez ▸ sum_le_sum (fun y _ ↦ hp y)) ht
    have ex := at_zero neg hsum x
    have gx : g x = 1 := by simp [g,excess,mark,hx,h]
    rw [gx,mul_one,mul_one,sub_eq_zero] at ex
    exact_mod_cast ex.symm

end WeightedChains.DThree.PathPolynomial
