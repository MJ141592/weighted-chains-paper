import WeightedChains.DThree.Eventual.Peaks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The width of a rank residue on a square

We use real cosines throughout. Fold negative frequencies against positive
ones and allow a single Nyquist term for an even modulus. On squares the
first harmonic controls all pairwise comparisons with a quantitative gap.
-/
namespace WeightedChains.DThree.SquareFourier
open Finset Real Eventual
noncomputable section

def folded (p s : ℕ) (f : ℕ → ℝ) :=
  f 0 + (∑ j ∈ range p, f (j+1)) + ∑ j ∈ range s, f (j+1)

private theorem dirichlet (x : ℝ) (N : ℕ) :
    2*sin x * (∑ j ∈ range N, cos (2*x*((j:ℝ)+1))) =
      sin ((2*N+1)*x) - sin x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_add,Nat.cast_one]
    have h := sin_sub_sin ((2*((N:ℝ)+1)+1)*x) ((2*(N:ℝ)+1)*x)
    rw [show ((2*((N:ℝ)+1)+1)*x-(2*(N:ℝ)+1)*x)/2=x by ring,
      show ((2*((N:ℝ)+1)+1)*x+(2*(N:ℝ)+1)*x)/2=2*x*((N:ℝ)+1) by ring] at h
    linarith

theorem orthogonal {p s k : ℕ} (len : 1+p+s=3*k+1) (r : ℤ) :
    folded p s (fun j ↦ cos (2*(r*(π/(3*(k:ℝ)+1)))*j)) =
      if (r : Phase k) = 0 then 3*(k:ℝ)+1 else 0 := by
  have size : (1:ℝ)+p+s=3*(k:ℝ)+1 := by exact_mod_cast len
  have mp : 0 < 3*(k:ℝ)+1 := by positivity
  let x := r*(π/(3*(k:ℝ)+1))
  split
  next eq =>
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd r (3*k+1)).mp eq
    have ar : (r:ℝ) = (3*(k:ℝ)+1)*a := by exact_mod_cast ha
    have term (j : ℕ) : cos (2*x*j) = 1 := by
      rw [show 2*x*j=((a*j:ℤ):ℝ)*(2*π) by
        unfold x; rw [ar]; push_cast; field_simp,cos_int_mul_two_pi]
    change folded p s (fun j ↦ cos (2*x*j)) = _
    simp only [folded,term]; simpa using size
  next ne =>
    have sn : sin x ≠ 0 := by
      intro h
      obtain ⟨a,ha⟩ := sin_eq_zero_iff.mp h
      apply ne
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
      refine ⟨a,?_⟩
      have eq : (r:ℝ) = (3*(k:ℝ)+1)*a := by
        unfold x at ha
        field_simp at ha
        linarith
      exact_mod_cast eq
    change folded p s (fun j ↦ cos (2*x*j)) = _
    unfold folded
    simp only [Nat.cast_zero,mul_zero,cos_zero,Nat.cast_add,Nat.cast_one]
    apply (mul_right_injective₀ (show 2*sin x ≠ 0 from mul_ne_zero two_ne_zero sn))
    dsimp only
    rw [mul_zero,mul_add,mul_add,dirichlet,dirichlet]
    have angle : (2*(s:ℝ)+1)*x = r*(2*π)-(2*(p:ℝ)+1)*x := by
      have a : (3*(k:ℝ)+1)*x=r*π := by unfold x; field_simp
      rw [←size] at a
      linarith
    rw [angle,sin_int_mul_two_pi_sub]
    ring

def angle (k n : ℕ) (r : ℤ) := (2*(r:ℝ)-3*n)*(π/(3*(k:ℝ)+1))

def coeff (k n j : ℕ) :=
  (cos ((π/(3*(k:ℝ)+1))*j) * cos (2*((π/(3*(k:ℝ)+1))*j)))^n

def term (k n : ℕ) (r : ℤ) (j : ℕ) := coeff k n j * cos (angle k n r * j)

private theorem four (x t : ℝ) :
    4*(cos t * cos (2*t)) * cos x =
      cos (x+3*t) + cos (x+t) + cos (x-t) + cos (x-3*t) := by
  rw [show x+3*t=x+2*t+t by ring,show x+t=x+2*t-t by ring,
    show x-t=x-2*t+t by ring,show x-3*t=x-2*t-t by ring]
  simp only [cos_add,cos_sub]
  ring

private theorem recurrence (k n : ℕ) (r : ℤ) (j : ℕ) :
    4*term k (n+1) r j = term k n r j + term k n (r-1) j + term k n (r-2) j + term k n (r-3) j := by
  let t := (π/(3*(k:ℝ)+1))*j
  let x := angle k (n+1) r*j
  have h := congrArg (fun z ↦ coeff k n j * z) (four x t)
  unfold term
  rw [show angle k n r * j=x+3*t by unfold x t angle; push_cast; ring,
    show angle k n (r-1)*j=x+t by unfold x t angle; push_cast; ring,
    show angle k n (r-2)*j=x-t by unfold x t angle; push_cast; ring,
    show angle k n (r-3)*j=x-3*t by unfold x t angle; push_cast; ring]
  unfold coeff at *
  rw [pow_succ]
  dsimp only [x,t] at h
  unfold x t
  linarith only [h]

theorem inversion {k p s : ℕ} (len : 1+p+s=3*k+1) (n : ℕ) (r : ℤ) :
    (3*(k:ℝ)+1)*(family n k (r:Phase k)).card =
      4^n * folded p s (term k n r) := by
  induction n generalizing r with
  | zero =>
    have val : (family 0 k (r:Phase k)).card = if (r:Phase k) = 0 then 1 else 0 := by
      simp [family,phase,WeightedChains.Cube.rank,eq_comm]; split <;> simp
    have fn : term k 0 r = fun j : ℕ ↦ cos (2*(r*(π/(3*(k:ℝ)+1)))*j) := by
      funext j; simp [term,coeff,angle,mul_assoc]
    rw [val,fn,orthogonal len]
    split <;> simp
  | succ n ih =>
    rw [card_family_step]
    simp only [Nat.cast_add,mul_add,←Int.cast_one (R := Phase k),
      ←Int.cast_ofNat (R := Phase k),←Int.cast_sub,ih]
    rw [pow_succ,mul_assoc,←mul_add,←mul_add,←mul_add]
    congr 1
    simp only [folded,mul_add,mul_sum,recurrence,sum_add_distrib]
    ring

private theorem scale {k : ℝ} (hk : 100 ≤ k) :
    1.04 ≤ π/(3*k+1)*k ∧ π/(3*k+1)*k ≤ 1.05 := by
  have den : 0 < 3*k+1 := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ den,div_le_iff₀ den]
  constructor <;> nlinarith [pi_gt_d2,pi_lt_d2]

private theorem exp_three : 20 < exp 3 ∧ exp 3 < 21 := by
  rw [show (3:ℝ)=(3:ℕ)* (1:ℝ) by norm_num,exp_nat_mul]
  have lo := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3
  have hi := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 3
  constructor <;> linarith

theorem leading {k : ℕ} (hk : 100 ≤ k) : 1/21 ≤ coeff k (k^2) 1 := by
  let t := π/(3*(k:ℝ)+1)
  let z := cos t * cos (2*t)
  have big : (100:ℝ) ≤ k := by exact_mod_cast hk
  have tt : t*(k:ℝ) ≤ 1.05 := (scale big).2
  have pos : 0 < t := by unfold t; positivity
  have ht : t ≤ 0.011 := by nlinarith
  have lo : 1-5/2*t^2 ≤ z := by
    have h : 0 ≤ cos t := by nlinarith [one_sub_sq_div_two_le_cos (x := t)]
    have f := mul_le_mul (one_sub_sq_div_two_le_cos (x := t))
      (one_sub_sq_div_two_le_cos (x := 2*t)) (by nlinarith) h
    unfold z
    linarith [show 0 ≤ t^4 by positivity]
  have good : 0.99 ≤ z := by nlinarith
  have zp : 0 < z := by linarith
  have bound : -3 ≤ (k:ℝ)^2 * log z := by
    have aux := log_le_sub_one_of_pos (inv_pos.mpr zp)
    rw [log_inv] at aux
    have step : -log z * z ≤ 1-z := by
      have h := mul_le_mul_of_nonneg_right aux zp.le
      rw [sub_mul, inv_mul_cancel₀ zp.ne',one_mul] at h
      exact h
    apply (mul_le_mul_iff_left₀ zp).mp
    have st := mul_le_mul_of_nonneg_left (step.trans (show 1-z ≤ 5/2*t^2 by linarith))
      (sq_nonneg (k:ℝ))
    have h2 := pow_le_pow_left₀ (by positivity) tt 2
    linarith only [st,h2,good]
  simp only [coeff,Nat.cast_one,mul_one]
  change 1/21 ≤ z^(k^2)
  calc
    _ ≤ exp (-3) := by
      rw [exp_neg,←one_div]; exact one_div_le_one_div_of_le (exp_pos _) exp_three.2.le
    _ ≤ exp (((k^2:ℕ):ℝ)*log z) := exp_le_exp.mpr (by push_cast; exact bound)
    _ = _ := by rw [exp_nat_mul,exp_log zp]

private theorem small_angle {x : ℝ} (hx : 0 ≤ x) (lo : x ≤ π/4) :
    |cos x * cos (2*x)| ≤ exp (-(25/18)*x^2) := by
  have c : 0 ≤ cos (2*x) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩
  have le : x ≤ 1 := by linarith [pi_lt_d2]
  have s : 5/6*x ≤ sin x := by
    nlinarith [sin_ge_sub_cube hx,
      mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith) hx]
  rw [abs_mul,abs_of_nonneg c]
  apply le_trans (mul_le_of_le_one_left c (abs_cos_le_one x))
  rw [cos_two_mul']
  linarith only [sin_sq_add_cos_sq x,pow_le_pow_left₀ (by positivity) s 2,
    add_one_le_exp (-(25/18)*x^2)]

private theorem large_angle {x : ℝ} (hx : π/4 ≤ x) (hi : x ≤ π/2) :
    |cos x * cos (2*x)| ≤ exp (-1/8) := by
  have c := cos_nonneg_of_mem_Icc (x := x) ⟨by linarith [pi_pos],hi⟩
  rw [abs_mul,abs_of_nonneg c]
  apply le_trans (mul_le_of_le_one_right c (abs_cos_le_one _))
  apply le_trans (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) hx)
  rw [cos_pi_div_four]
  have : √2 ≤ (3:ℝ)/2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [add_one_le_exp (-1/8)]

theorem higher {k j : ℕ} (hk : 100 ≤ k) (hj : 2 ≤ j) (top : 2*j ≤ 3*k+1) :
    |coeff k (k^2) j| ≤ (1/20:ℝ)^j := by
  have big : (100:ℝ) ≤ k := by exact_mod_cast hk
  have small : (2:ℝ) ≤ j := by exact_mod_cast hj
  have high : (2:ℝ)*j ≤ 3*k+1 := by exact_mod_cast top
  let t := π/(3*(k:ℝ)+1)
  have pos : 0 < t := by unfold t; positivity
  have hi : t*j ≤ π/2 := by
    have := mul_le_mul_of_nonneg_left high pos.le
    have eq : t*(3*k+1)=π := div_mul_cancel₀ _ (by positivity)
    linarith
  rw [coeff,abs_pow]
  suffices |cos (t*j) * cos (2*(t*j))|^(k^2) ≤ exp (j*(-3:ℝ)) by
    apply this.trans
    rw [exp_nat_mul,exp_neg,←one_div]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) exp_three.1.le) _
  rcases le_total (t*j) (π/4) with lo | lo
  · apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (small_angle (by positivity) lo) _)
    rw [←exp_nat_mul,exp_le_exp,Nat.cast_pow]
    have st : 1.04*(j:ℝ) ≤ (t*j)*k := by
      have a : 1.04 ≤ t*k := (scale big).1
      linarith [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (j:ℝ))]
    nlinarith only [pow_le_pow_left₀ (by positivity) st 2,
      mul_le_mul_of_nonneg_left small (show 0 ≤ (j:ℝ) by positivity)]
  · apply le_trans (pow_le_pow_left₀ (abs_nonneg _) (large_angle lo hi) _)
    rw [←exp_nat_mul,exp_le_exp,Nat.cast_pow]
    nlinarith

private theorem scaled_sine (x : ℝ) (j : ℕ) : |sin (x*j)| ≤ j * |sin x| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,sin_add,add_mul,one_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem scaled_cosine (x y : ℝ) (j : ℕ) :
    |cos (x*j)-cos (y*j)| ≤ (j:ℝ)^2*|cos x-cos y| := by
  rw [cos_sub_cos,cos_sub_cos,
    show (x*j+y*j)/2=((x+y)/2)*j by ring,show (x*j-y*j)/2=((x-y)/2)*j by ring]
  simp only [abs_mul]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (scaled_sine _ _) (abs_nonneg _))
    (scaled_sine _ _) (abs_nonneg _) (by positivity))
  exact le_of_eq (by ring)

private theorem weight (i : ℕ) : ((i:ℝ)+2)^2 * (1/20:ℝ)^(i+2) ≤ 1/100*(1/5)^i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [Nat.cast_succ,show i+1+2=i+2+1 by omega,pow_succ (1/20:ℝ) (i+2),pow_succ (1/5:ℝ) i]
    have step : ((i:ℝ)+1+2)^2 ≤ 4*((i:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
    linarith only [mul_le_mul_of_nonneg_right step (show 0 ≤ (1/20:ℝ)^(i+2) by positivity),ih]

private theorem total (N : ℕ) :
    ∑ i ∈ range N, (1/100:ℝ)*(1/5)^i ≤ 1/80 := by
  suffices (∑ i ∈ range N, (1/100:ℝ)*(1/5)^i) + 1/80*(1/5)^N = 1/80 by
    linarith [show 0 ≤ (1/80:ℝ)*(1/5)^N by positivity]
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,pow_succ]
    linarith

variable {k : ℕ}

private theorem residual (hk : 100 ≤ k) (r s : ℤ)
    (N : ℕ) (fit : 2*N ≤ 3*k+1) :
    |(∑ j ∈ range N, term k (k^2) r (j+1)) - (∑ j ∈ range N, term k (k^2) s (j+1)) -
      (term k (k^2) r 1 - term k (k^2) s 1)| ≤
    1/80*|cos (angle k (k^2) r) - cos (angle k (k^2) s)| ∨ N=0 := by
  cases N with
  | zero => exact Or.inr rfl
  | succ N =>
    left
    let d := |cos (angle k (k^2) r) - cos (angle k (k^2) s)|
    rw [sum_range_succ',sum_range_succ',zero_add,
      add_sub_add_comm,add_sub_cancel_right,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (total N) (show 0 ≤ d from abs_nonneg _))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have lt := mem_range.mp hi
    simp only [term,←mul_sub,abs_mul]
    apply le_trans (mul_le_mul (higher hk (by omega : 2 ≤ i+1+1) (by omega))
      (scaled_cosine _ _ _) (abs_nonneg _) (by positivity))
    rw [←mul_assoc,mul_comm ((1/20:ℝ)^_)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_assoc,one_add_one_eq_two] using weight i

theorem width_comparison (hk : 100 ≤ k) (r s : ℤ)
    (h : cos (angle k (k^2) s) ≤ cos (angle k (k^2) r)) :
    let d := cos (angle k (k^2) r) - cos (angle k (k^2) s)
    let w := (3*(k:ℝ)+1)*((family (k^2) k (r:Phase k)).card - ((family (k^2) k (s:Phase k)).card:ℝ))
    4^(k^2)*d/16 ≤ w ∧ w ≤ 4^(k^2)*3*d := by
  intro d w
  let p := (3*k+1)/2
  let q := (3*k)/2
  have len : 1+p+q = 3*k+1 := by unfold p q; omega
  have dp : 0 ≤ d := sub_nonneg.mpr h
  have exp : w = 4^(k^2)*(folded p q (term k (k^2) r) - folded p q (term k (k^2) s)) := by
    unfold w
    rw [mul_sub,inversion len,inversion len,mul_sub]
  have one : term k (k^2) r 1 - term k (k^2) s 1 = coeff k (k^2) 1 * d := by
    simp [term,d,mul_sub]
  have zero : term k (k^2) r 0 = term k (k^2) s 0 := by simp [term]
  have lo := mul_le_mul_of_nonneg_right (leading hk) dp
  have up : coeff k (k^2) 1*d ≤ 1*d := by
    apply mul_le_mul_of_nonneg_right _ dp
    apply (le_abs_self _).trans
    rw [coeff,abs_pow,abs_mul]
    exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
      (abs_cos_le_one _))
  have a := (residual hk r s p (by unfold p; omega)).resolve_right (by unfold p; omega)
  have b := (residual hk r s q (by unfold q; omega)).resolve_right (by unfold q; omega)
  rw [one,abs_of_nonneg (sub_nonneg.mpr h),abs_le] at a b
  rw [exp,mul_div_assoc,mul_assoc (4^(k^2):ℝ) 3 d]
  unfold folded
  rw [zero]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity) <;>
    unfold d at * <;> linarith only [a.1,a.2,b.1,b.2,lo,up,dp]

private theorem abs_sum (hk : 100 ≤ k) (r : ℤ)
    (N : ℕ) (fit : 2*N ≤ 3*k+1) :
    |∑ j ∈ range N, term k (k^2) r (j+1)| ≤ 1+1/80 := by
  cases N with
  | zero => norm_num
  | succ N =>
    rw [sum_range_succ',zero_add,add_comm]
    apply (abs_add_le ..).trans
    apply add_le_add
    · rw [term,abs_mul,coeff,abs_pow,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
        (pow_le_one₀ (by positivity) ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
          (abs_cos_le_one _)))
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (total N)
    apply sum_le_sum
    intro i hi
    have lt := mem_range.mp hi
    rw [term,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
    apply (higher hk (by omega : 2 ≤ i+1+1) (by omega)).trans
    apply le_trans _ (weight i)
    exact le_mul_of_one_le_left (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) i])

theorem width_upper (hk : 100 ≤ k) (r : ℤ) :
    (3*(k:ℝ)+1)*(family (k^2) k (r:Phase k)).card ≤ 4^(k^2)*4 := by
  let p := (3*k+1)/2
  let q := (3*k)/2
  have len : 1+p+q = 3*k+1 := by unfold p q; omega
  rw [inversion len]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have zero : term k (k^2) r 0 = 1 := by simp [term,coeff]
  unfold folded
  linarith [zero,(abs_le.mp (abs_sum hk r p (by unfold p; omega))).2,
    (abs_le.mp (abs_sum hk r q (by unfold q; omega))).2]

private theorem cos_gap {x y m : ℝ} (pos : 0 < m) (small : |x| ≤ 1)
    (away : 2 ≤ |y|) (top : |y| ≤ m) :
    (y/m)^2/2 ≤ cos (x*(π/m)) - cos (y*(π/m)) := by
  have angle_bound : |y*(π/m)| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < π/m),←mul_div_assoc,div_le_iff₀ pos,mul_comm π]
    exact mul_le_mul_of_nonneg_right top pi_pos.le
  have lo := one_sub_sq_div_two_le_cos (x := x*(π/m))
  have hi := cos_le_one_sub_mul_cos_sq angle_bound
  rw [show 2/π^2*(y*(π/m))^2 = 2*(y/m)^2 by field_simp]
    at hi
  have xy : x^2*π^2 ≤ 3*y^2 := by
    have e := pow_le_pow_left₀ (abs_nonneg x) small 2
    have f := pow_le_pow_left₀ (by norm_num) away 2
    rw [sq_abs] at e f
    have p := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
    nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg π)]
  have h : (x*(π/m))^2 ≤ 3*(y/m)^2 := by
    rw [←mul_div_assoc,div_pow,div_pow,mul_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right xy (sq_nonneg _)
  linarith

open WeightedChains.Cube

/-- A quantitative bound at every nonpeak, even just one step away.
The integer representative r is chosen within half a period of the center.
The distance in the square on the left is twice the rank distance in units
of the period. -/
theorem phase_gap (hk : 100 ≤ k) (r : ℤ)
    (away : 2 ≤ |2*r-3*(k:ℤ)^2|) (top : |2*r-3*(k:ℤ)^2| ≤ 3*(k:ℤ)+1) :
    let peak : ℝ := (lowerResidueFinset (k^2) 3 k).card
    let current : ℝ := (family (k^2) k (r:Phase k)).card
    peak * ((2*(r:ℝ) - 3*(k:ℝ)^2)/(3*k+1))^2 ≤ 128 * (peak-current) := by
  intro peak current
  let z : ℤ := lowerMiddleRank (k^2) 3
  have eq : ((family (k^2) k (z:Phase k)).card:ℝ) = peak := by
    simp [z,peak,family_lower]
  have sm : |2*z-3*(k:ℤ)^2| ≤ 1 := by
    unfold z lowerMiddleRank
    rw [abs_le,← Nat.cast_pow]
    omega
  have gap : ((2*(r:ℝ) - 3*(k:ℝ)^2)/(3*k+1))^2/2 ≤
      cos (angle k (k^2) z) - cos (angle k (k^2) r) := by
    unfold angle
    push_cast
    exact cos_gap (by positivity) (by exact_mod_cast sm) (by exact_mod_cast away) (by exact_mod_cast top)
  have h := (width_comparison hk z r (by linarith [sq_nonneg ((2*(r:ℝ) - 3*(k:ℝ)^2)/(3*k+1))])).1
  have up := width_upper hk z
  rw [eq] at h up
  apply (mul_le_mul_iff_right₀ (show 0 < 3*(k:ℝ)+1 by positivity)).mp
  have a := mul_le_mul_of_nonneg_right up (sq_nonneg ((2*(r:ℝ) - 3*(k:ℝ)^2)/(3*k+1)))
  have b := mul_le_mul_of_nonneg_left gap (show 0 ≤ (4:ℝ)^(k^2) by positivity)
  unfold current
  linarith only [a,b,h]

end
end WeightedChains.DThree.SquareFourier
