import WeightedChains.DThree.OrbitMasks
import WeightedChains.DThree.ProjectionEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Expanding a set of bad masks by erasing a block

An exponentially small set separated from its bitwise reflection has a
large projection onto the complement of some short block. Averaging the
projection estimate, instead of just the size estimate, will allow a
multiplicative bound even for a very small set of missed central words.
-/

namespace WeightedChains.DThree.MaskExpansion
open WeightedChains.Cube CubeConcentration AntipodalConcentration
open ProjectionEntropy Finset Real

noncomputable section
variable {n s : ℕ}

private theorem pair_exp (a b t : ℝ) (edge : |a-b| ≤ 1) :
    (exp (t*a) + exp (t*b))/2 ≤ exp (t^2/8) * exp (t*((a+b)/2)) := by
  have aux : (t*(a-b)/2)^2/2 ≤ t^2/8 := by
    have sq := sq_le_sq.mpr (show |a-b| ≤ |(1:ℝ)| by simpa using edge)
    nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg t)]
  calc
    _ = cosh (t*(a-b)/2) * exp (t*((a+b)/2)) := by
      rw [cosh_eq, div_mul_eq_mul_div, add_mul, ← exp_add, ← exp_add]
      congr 3 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((cosh_le_exp_half_sq _).trans (exp_le_exp.mpr aux)) (exp_pos _).le

theorem exp_bound (f : Cube n 1 → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDistance x y : ℝ)) (t : ℝ) :
    mean (fun x ↦ exp (t * f x)) ≤ exp (n*t^2/8 + t * mean f) := by
  induction n with
  | zero =>
    have c : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    conv => lhs; rw [c]
    conv => rhs; rw [c]
    simp only [mean_const, Nat.cast_zero, zero_mul, zero_div, zero_add, le_refl]
  | succ n ih =>
    rw [mean_succ, mean_succ f]
    apply le_trans (mean_mono (g := fun x ↦ exp (t^2/8) * exp (t * halve f x))
      fun x ↦ pair_exp _ _ t (edge_bound f hf x))
    rw [mean_mul_left]
    apply le_trans (mul_le_mul_of_nonneg_left (ih _ (halve_lipschitz f hf)) (exp_pos _).le)
    rw [← exp_add, Nat.cast_succ]
    exact le_of_eq (congrArg exp (by ring))

private theorem deviation (f : Cube n 1 → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ (hammingDistance x y : ℝ))
    (A : Finset (Cube n 1)) (t : ℝ) (ht : 0 ≤ t)
    (high : ∀ x ∈ A, (s:ℝ)/2 ≤ f x - mean f) :
    (A.card : ℝ) ≤ 2^n * exp (n*t^2/8 - t*s/2) := by
  have h := (div_le_iff₀ (show 0 < (2:ℝ)^n by positivity)).mp
    (exp_bound f hf t)
  have lo : A.card * exp (t*(mean f + s/2)) ≤ ∑ x, exp (t * f x) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact le_trans (sum_le_sum (s := A) fun x hx ↦ exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith [high x hx]) ht))
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ ↦ (exp_pos _).le)
  apply (mul_le_mul_iff_left₀ (exp_pos (t*(mean f + s/2)))).mp
  apply le_trans (lo.trans h)
  rw [mul_assoc, ← exp_add, mul_comm _ ((2:ℝ)^n)]
  exact le_of_eq (congrArg ((2:ℝ)^n * ·) (congrArg exp (by ring)))

theorem antipodal (E : Finset (Cube n 1)) (t : ℝ) (ht : 0 ≤ t)
    (apart : ∀ x ∈ E, ∀ y ∈ E, s ≤ hammingDistance x (reflect y)) :
    (E.card : ℝ) ≤ 2^n * exp (n*t^2/8 - t*s/2) := by
  rcases E.eq_empty_or_nonempty with rfl | ne
  · simp only [card_empty, Nat.cast_zero]; positivity
  let f : Cube n 1 → ℝ := fun x ↦ distanceTo E ne x
  have lip := distanceTo_lipschitz E ne
  by_cases h : (s:ℝ)/2 ≤ mean f
  · apply deviation (fun x ↦ -f x) (fun x y ↦ by
      rw [neg_sub_neg, abs_sub_comm]; exact lip x y) E t ht
    intro x hx
    have z : distanceTo E ne x = 0 :=
      Nat.eq_zero_of_le_zero ((inf'_le (hammingDistance x) hx).trans_eq (hammingDist_self x))
    have eq : f x = 0 := by simp [f,z]
    simpa only [eq,neg_zero,zero_sub,mean,sum_neg_distrib,neg_div,neg_neg] using h
  · rw [← card_reflectFinset E]
    apply deviation f lip _ t ht
    intro x hx
    have far : s ≤ distanceTo E ne x := by
      refine le_inf' ne _ fun y hy ↦ ?_
      rw [hammingDistance_comm]
      simpa using apart y hy (reflect x) (mem_reflectFinset_iff.mp hx)
    have le : (s:ℝ) ≤ f x := Nat.cast_le.mpr far
    linarith

/-- Numerical conditions on the masks for one pair of words. -/
structure Plan (n : ℕ) where
  s : ℕ
  q : ℕ
  t : ℝ
  blocks : List (Finset (Fin n))
  disjoint : blocks.Pairwise Disjoint
  pos : 0 < q
  rate : 0 ≤ t
  small : 2^n * exp (n*t^2/8 - t*s/2) < (q:ℝ)^blocks.length

def Plan.factor (P : Plan n) : ℕ :=
  (P.blocks.map fun J ↦ P.q * 2 ^ Jᶜ.card).sum

/-- A bad set is paid for by its projections. -/
theorem Plan.expand (P : Plan n) (E : Finset (Cube n 1))
    (apart : ∀ x ∈ E, ∀ y ∈ E, P.s ≤ hammingDistance x (reflect y)) :
    E.card ≤ (P.blocks.map fun J ↦ P.q * (E.image (restriction Jᶜ)).card).sum := by
  by_contra! h
  have ne : E.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  have large : P.q ^ P.blocks.length ≤ E.card := by
    refine projection_power E ne _ P.pos _ P.disjoint ?_
    intro J hj
    exact (List.single_le_sum (fun a _ ↦ Nat.zero_le a) _
      (List.mem_map_of_mem (f := fun J : Finset (Fin n) ↦
        P.q * (E.image (restriction Jᶜ)).card) hj)).trans h.le
  exact ((antipodal E _ P.rate apart).trans_lt P.small).not_ge (by exact_mod_cast large)

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If every projected mask can occur for at most H base permutations,
the entire bad set inherits the small factor, times H. -/
theorem Plan.count (P : Plan n) (act : Cube n 1 → Equiv.Perm α) (D : Finset α)
    (apart : ∀ a x y, act x a ∈ D → act y a ∈ D → P.s ≤ hammingDistance x (reflect y))
    (H : ℕ)
    (bound : ∀ J ∈ P.blocks, ∀ z : ↥(Jᶜ) → Fin 2,
      (univ.filter fun a ↦ z ∈ ((univ.filter fun x ↦ act x a ∈ D).image
        (restriction Jᶜ))).card ≤ H) :
    2^n * D.card ≤ P.factor * H := by
  classical
  let E (a : α) := univ.filter fun x ↦ act x a ∈ D
  have total : ∑ a, (E a).card = 2^n * D.card := by
    have one (x : Cube n 1) : ∑ a, (if act x a ∈ D then 1 else 0 : ℕ) = D.card := by
      rw [Equiv.sum_comp (act x) (fun a ↦ if a ∈ D then (1:ℕ) else 0)]
      simp
    simp only [E, card_filter]
    rw [sum_comm]
    simp [one, Cube]
  have per (J) (hj : J ∈ P.blocks) :
      ∑ a, ((E a).image (restriction Jᶜ)).card ≤ 2^Jᶜ.card * H := by
    have h := sum_le_sum (s := univ) fun z _ ↦ bound J hj z
    change (∑ z : ↥(Jᶜ) → Fin 2, (univ.filter fun a ↦
      z ∈ ((E a).image (restriction Jᶜ))).card) ≤ _ at h
    simp only [card_filter] at h
    rw [sum_comm] at h
    simpa only [← card_filter, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
      smul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using h
  have aux (L : List (Finset (Fin n))) (sub : L ⊆ P.blocks) :
      ∑ a, (L.map fun J ↦ P.q * ((E a).image (restriction Jᶜ)).card).sum ≤
      (L.map fun J ↦ P.q * 2^Jᶜ.card).sum * H := by
    induction L with
    | nil => simp
    | cons J L ih =>
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, add_mul, ← mul_sum, mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (per J (sub (by simp))))
        (ih fun j hj ↦ sub (by simp [hj]))
  rw [← total]
  exact le_trans (sum_le_sum (s := univ) fun a _ ↦ P.expand (E a)
    fun x hx y hy ↦ apart a x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    (aux P.blocks (fun _ h ↦ h))

end
end WeightedChains.DThree.MaskExpansion
