import Mathlib

/-! The quantitative gain from the two digit transfers used to approach the middle.
The summands are logarithms of successive multinomial-coefficient ratios. -/

namespace WeightedChains.DThree.Diagonal

open Finset Real

private theorem log_ratio_lower {a b : ℝ} (hb : 0 < b) (hle : b ≤ a) :
    2*(a-b)/(a+b) ≤ log (a/b) := by
  have hs : 0 < a+b := by linarith
  let x := (a-b)/(a+b)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hle) hs.le
  have hx' : x < 1 := (div_lt_one hs).mpr (by linarith)
  have hratio : (1+x)/(1-x) = a/b := by
    apply (div_eq_div_iff (by linarith : 1-x ≠ 0) hb.ne').mpr
    dsimp [x]
    field_simp [hs.ne']
    ring
  have h := Real.sum_range_le_log_div hx hx' 1
  rw [hratio] at h
  simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at h
  dsimp [x] at h
  rw [mul_div_assoc]
  linarith

noncomputable def transferLog (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, log ((a-i)/(b+i+1))

private theorem log_factorial_succ (j : ℕ) :
    log ((j+1).factorial : ℝ) = log ((j:ℝ)+1) + log (j.factorial : ℝ) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul (by positivity) (by positivity)]

/-- The log gain is the change in the two factorials in the denominator of
the type multiplicity when moving m digits from the first count to the second. -/
theorem transferLog_factorials (a b m : ℕ) (hm : m ≤ a) :
    transferLog a b m = (log (a.factorial : ℝ) + log (b.factorial : ℝ)) -
      (log ((a-m).factorial : ℝ) + log ((b+m).factorial : ℝ)) := by
  induction m with
  | zero => simp [transferLog]
  | succ m ih =>
    have hsub : a-m = (a-(m+1))+1 := by omega
    have ha : (a:ℝ)-m = ((a-(m+1):ℕ):ℝ)+1 := by
      rw [Nat.cast_sub hm,Nat.cast_add_one]; ring
    have hfirst : log ((a-m).factorial : ℝ) = log ((a:ℝ)-m) + log ((a-(m+1)).factorial : ℝ) := by
      rw [hsub,log_factorial_succ,ha]
    have hsecond : log ((b+(m+1)).factorial : ℝ) =
        log ((b:ℝ)+m+1) + log ((b+m).factorial : ℝ) := by
      simpa only [Nat.cast_add,Nat.add_assoc] using log_factorial_succ (b+m)
    unfold transferLog
    rw [sum_range_succ]
    change transferLog a b m + _ = _
    rw [ih (by omega),hfirst,hsecond,
      Real.log_div (by rw [ha]; positivity) (by positivity)]
    ring

private theorem sum_steps (a b : ℝ) (m : ℕ) :
    (∑ i ∈ range m, 2*(a-b-2*(i:ℝ)-1)/(a+b+1)) = 2*m*(a-b-m)/(a+b+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem transferLog_lower {a b : ℝ} {m : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : m = 0 ∨ 2*(m:ℝ) ≤ a-b) :
    2*(m:ℝ)^2/(a+b+1) ≤ transferLog a b m := by
  rcases hm with rfl | hm
  · simp [transferLog]
  calc
    _ ≤ 2*m*(a-b-m)/(a+b+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) (show 0 ≤ a-b-2*m by linarith)]
    _ = _ := (sum_steps a b m).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hlt : (i:ℝ)+1 ≤ m := by exact_mod_cast (mem_range.mp hi)
      have h := log_ratio_lower (a := a-i) (b := b+i+1) (by positivity) (by linarith)
      rw [show a-i-(b+i+1) = a-b-2*i-1 by ring,show a-i+(b+i+1) = a+b+1 by ring] at h
      exact h

private theorem two_squares {a b : ℝ} (u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*(3*u+v)^2/(9*a+b) ≤ 2*u^2/a + 2*v^2/b := by
  have hd : 0 < 9*a+b := by positivity
  field_simp
  nlinarith [sq_nonneg (b*u-3*a*v)]

theorem two_transfer_log_gain {a b c d : ℝ} {u v : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : u = 0 ∨ 2*(u:ℝ) ≤ a-b) (hv : v = 0 ∨ 2*(v:ℝ) ≤ c-d) :
    2*(3*(u:ℝ)+v)^2/(9*(a+b+1)+(c+d+1)) ≤ transferLog a b u + transferLog c d v :=
  (two_squares (u:ℝ) (v:ℝ) (by positivity) (by positivity)).trans
    (add_le_add (transferLog_lower ha hb hu) (transferLog_lower hc hd hv))

/-- The exponential gain in the manuscript, expressed on a logarithmic scale. -/
theorem transferLog_scale {a b c d n : ℝ} {u v : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : a+b+c+d = n) (hn : 1000 ≤ n)
    (hu : u = 0 ∨ 2*(u:ℝ) ≤ a-b) (hv : v = 0 ∨ 2*(v:ℝ) ≤ c-d)
    (hgain : 6*n/25 ≤ 3*(u:ℝ)+v) :
    n/80 ≤ transferLog a b u + transferLog c d v := by
  apply le_trans _ (two_transfer_log_gain ha hb hc hd hu hv)
  apply (le_div_iff₀ (by positivity)).mpr
  have sq := sq_le_sq' (by linarith : -(3*(u:ℝ)+v) ≤ 6*n/25) hgain
  have den : 9*(a+b+1)+(c+d+1) ≤ 9*n+10 := by linarith
  have h := mul_le_mul_of_nonneg_left den (by linarith : 0 ≤ n/80)
  nlinarith [mul_nonneg (by linarith : 0 ≤ n) (by linarith : 0 ≤ n-1000)]

end WeightedChains.DThree.Diagonal
