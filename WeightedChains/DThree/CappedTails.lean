import WeightedChains.DThree.PathPolynomial.Estimates
import WeightedChains.DThree.SupportBands

/-! The capped four-letter path expansion, with the middle letters retained as
a Boolean cube, and the rank and support bounds for its rectangular hooks. -/

namespace WeightedChains.DThree.CappedTails

open WeightedChains.DThree.PathPolynomial WeightedChains.Cube Finset

/-- Positive induction for the capped path identity. Full paths may have
arbitrary outside digits. A surviving short path has paired extreme digits
and an independent Boolean factor. -/
theorem induction_from {R : Type*} [CommSemiring R] (x a b z : R) {n k : ℕ}
    (hk : 0 < k) (P : R → Prop) (add : ∀ {u v}, P u → P v → P (u+v))
    (full : ∀ l s t, l+s+2*t+k = n →
      P ((x+a+b+z)^l * (a+b)^s * (x*z)^t * basic x a b z k))
    (short : ∀ s t j, s+2*t+j = n → j < k → (n = 0 ∨ 0 < t+j) →
      P ((a+b)^s * (x*z)^t * basic x a b z j))
    (l s t j : ℕ) (dim : l+s+2*t+j = n) (width : j ≤ k) (started : s=0 ∨ 0<t+j) :
    P ((x+a+b+z)^l*(a+b)^s*(x*z)^t*basic x a b z j) := by
  let S := x+a+b+z
  let B := a+b
  let D := x*z
  change P (S^l * B^s * D^t * basic x a b z j)
  induction l generalizing s t j with
  | zero =>
    rw [pow_zero,one_mul]
    rcases eq_or_lt_of_le width with rfl | e
    · simpa [S,B,D] using full 0 s t (by omega)
    · apply short _ _ _ (by omega) e
      omega
  | succ l ih =>
    rcases eq_or_lt_of_le width with rfl | e
    · exact full _ _ _ dim
    · cases j with
      | zero =>
        have next := ih s t 1 (by omega) (by omega) (by omega)
        have base : basic x a b z 1 = S := by simp [basic,homogeneous,S]; ring
        rw [base] at next
        convert next using 1
        rw [basic,pow_succ]
        ring
      | succ j =>
        have up := ih s t (j+2) (by omega) (by omega) (by omega)
        have stay := ih (s+1) t (j+1) (by omega) (by omega) (by omega)
        have down := ih s (t+1) j (by omega) (by omega) (by omega)
        have split : S*basic x a b z (j+1) =
            basic x a b z (j+2) + B*basic x a b z (j+1) + D*basic x a b z j :=
          four_letter_split x a b z j
        convert add (add up stay) down using 1
        rw [pow_succ]
        calc
          _ = S^l*B^s*D^t*(S*basic x a b z (j+1)) := by ring
          _ = _ := by rw [split]; ring


/-- The capped expansion of a power of the sum of the four letters. -/
theorem capped_induction {R : Type*} [CommSemiring R] (x a b z : R) {n k : ℕ}
    (hk : 0 < k) (P : R → Prop) (add : ∀ {u v}, P u → P v → P (u+v))
    (full : ∀ l s t, l+s+2*t+k = n →
      P ((x+a+b+z)^l * (a+b)^s * (x*z)^t * basic x a b z k))
    (short : ∀ s t j, s+2*t+j = n → j < k → (n = 0 ∨ 0 < t+j) →
      P ((a+b)^s * (x*z)^t * basic x a b z j)) : P ((x+a+b+z)^n) := by
  simpa [basic] using induction_from x a b z hk P add full short n 0 0 0 (by omega) (by omega) (by omega)

/-- On a rectangle of lengths `3j` and `ell`, hook `i` crosses the corner at
the same rank for every `i`. The horizontal segment uses at most `j`
coordinates. Each remaining vertical step uses one further coordinate. -/
theorem hook_budget {n k R s t j b i ell : ℕ} (dim : n = s+2*t+j)
    (chain : 2*b+ell = s) (width : j < k)
    (nontrivial : n = 0 ∨ 0 < t+j) (cut : R ≤ n+k+1) (middle : 2*R ≤ 3*n)
    (hits : 3*t+s+b+i ≤ R) :
    R ≤ 3*t+s+b+3*j+ell-i ∧
      j + (R-(3*t+s+b+3*j)) ≤ k := by omega

end WeightedChains.DThree.CappedTails
