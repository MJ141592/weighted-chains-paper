import WeightedChains.DThree.Eventual.Blocks

/-! Orbit coefficients for averaging a weighted square over ordered pairs
of coordinates. Types are digit multiplicities. -/

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

abbrev Counts := Digit → ℕ

def remove (t : Counts) (a b : Digit) : Counts :=
  fun d ↦ t d - (if a=d then 1 else 0) - (if b=d then 1 else 0)

def extend (t : Counts) (a b : Digit) : Counts :=
  fun d ↦ (if a=d then 1 else 0) + (if b=d then 1 else 0) + t d

@[simp] theorem remove_extend (t : Counts) (a b : Digit) : remove (extend t a b) a b = t := by
  funext d
  dsimp [remove, extend]
  omega

def square {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1))
    (z : Word m) (a b : Digit) : Word (m+2) :=
  i.insertNth a (j.insertNth b z)

@[simp] theorem square_first {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1))
    (z : Word m) (a b : Digit) : square i j z a b i = a := by simp [square]

@[simp] theorem square_second {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1))
    (z : Word m) (a b : Digit) : square i j z a b (i.succAbove j) = b := by simp [square]

theorem type_insert {m : ℕ} (i : Fin (m+1)) (a : Digit) (z : Word m) (d : Digit) :
    typeOf (i.insertNth (α := fun _ ↦ Digit) a z) d = (if a=d then 1 else 0) + typeOf z d := by
  simp only [typeOf,card_filter,Fin.sum_univ_succAbove _ i,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]

@[simp] theorem type_square {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1))
    (z : Word m) (a b : Digit) : typeOf (square i j z a b) = extend (typeOf z) a b := by
  funext d
  simp [square,type_insert,extend,add_assoc]

@[simp] theorem rank_square {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1))
    (z : Word m) (a b : Digit) : rank (square i j z a b) = a.val + b.val + rank z := by
  simp [square,rank_insert,add_assoc]

theorem sum_square {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1)) (g : Word (m+2) → ℝ) :
    ∑ x, g x = ∑ z, ∑ a, ∑ b, g (square i j z a b) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (m+2) ↦ Digit) i
  let f := Fin.insertNthEquiv (fun _ : Fin (m+1) ↦ Digit) j
  rw [← e.sum_comp g, Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext a
    rw [← f.sum_comp (fun z ↦ g (e (a,z))), Fintype.sum_prod_type, sum_comm]
  rw [sum_comm]
  rfl

/-- Sum a function of a letter over its positions, retaining multiplicity. -/
theorem sum_digits {n : ℕ} (x : Word n) (f : Digit → ℝ) :
    ∑ i, f (x i) = ∑ a, (typeOf x a : ℝ) * f a := by
  have he (a : Digit) : (typeOf x a : ℝ) * f a =
      ∑ i : Fin n, if x i = a then f a else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [he]
  rw [sum_comm]
  simp

def score (w : Counts → Digit → Digit → ℕ) (t : Counts) : ℕ :=
  ∑ a, ∑ b, (t a * (t b - (if a=b then 1 else 0))) * w (remove t a b) a b

/-- The two successive indices enumerate all ordered pairs of distinct coordinates. -/
theorem pair_score {m : ℕ} (x : Word (m+2)) (w : Counts → Digit → Digit → ℕ) :
    (score w (typeOf x) : ℝ) =
      ∑ i : Fin (m+2), ∑ j : Fin (m+1),
        (w (remove (typeOf x) (x i) (x (i.succAbove j))) (x i) (x (i.succAbove j)) : ℝ) := by
  let f (a b : Digit) : ℝ := w (remove (typeOf x) a b) a b
  have hc (i : Fin (m+2)) (d : Digit) :
      typeOf (fun j ↦ x (i.succAbove j)) d = typeOf x d - (if x i = d then 1 else 0) := by
    have h := type_insert i (x i) (fun j ↦ x (i.succAbove j)) d
    change typeOf (i.insertNth (x i) (i.removeNth x)) d = _ at h
    rw [Fin.insertNth_self_removeNth] at h
    omega
  have hj (i : Fin (m+2)) : (∑ j : Fin (m+1), f (x i) (x (i.succAbove j))) =
      ∑ b, ((typeOf x b - (if x i = b then 1 else 0) : ℕ) : ℝ) * f (x i) b := by
    rw [sum_digits (fun j ↦ x (i.succAbove j)),sum_congr rfl (fun b _ ↦ by rw [hc])]
  change _ = ∑ i, ∑ j, f (x i) (x (i.succAbove j))
  simp_rw [hj]
  rw [sum_digits x (fun a ↦ ∑ b, ((typeOf x b - (if a=b then 1 else 0) : ℕ) : ℝ) * f a b)]
  simp [score,f,mul_sum,mul_assoc]

/-- The sum on all ordered coordinate pairs, grouped by their two digits. -/
theorem sum_score_eq {m : ℕ} (w : Counts → Digit → Digit → ℕ) (g : Word (m+2) → ℝ) :
    ∑ x, (score w (typeOf x) : ℝ) * g x =
      ∑ i, ∑ j, ∑ z, ∑ a, ∑ b, (w (typeOf z) a b : ℝ) * g (square i j z a b) := by
  simp_rw [pair_score, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_square i j]
  simp only [square_first,square_second,type_square,remove_extend]

/-- Local linear inequalities on all square fibres add up to the type-polynomial inequality. -/
theorem sum_score_nonpos {m : ℕ} (w : Counts → Digit → Digit → ℕ) (g : Word (m+2) → ℝ)
    (h : ∀ i j z, ∑ a, ∑ b, (w (typeOf z) a b : ℝ) * g (square i j z a b) ≤ 0) :
    ∑ x, (score w (typeOf x) : ℝ) * g x ≤ 0 := by
  rw [sum_score_eq]
  exact sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ sum_nonpos fun z _ ↦ h i j z

end WeightedChains.DThree.PathPolynomial
