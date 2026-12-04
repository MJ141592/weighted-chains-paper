import Mathlib

/-! Carry-free extraction of coefficients of an integer polynomial evaluated
at a large natural base. The coefficient sum bound permits repeated indices. -/
namespace WeightedChains.DThree.FibreRadix
open Finset
variable {ι : Type*}

/-- Evaluate a finite polynomial given a list of coefficient addresses. -/
def pack (B : ℕ) (s : Finset ι) (atIndex wt : ι → ℕ) : ℕ :=
  ∑ x ∈ s, B^(atIndex x) * wt x

/-- In a carry-free evaluation the base-B digit is the total weight of
all terms with that address. -/
theorem digit_pack {B i : ℕ} (s : Finset ι) (idx wt : ι → ℕ)
    (small : ∑ x ∈ s, wt x < B) :
    pack B s idx wt / B^i % B = ∑ x ∈ s.filter (fun x ↦ idx x=i), wt x := by
  classical
  have bp : 0 < B := by omega
  let low := ∑ x ∈ s, if idx x < i then B^(idx x) * wt x else 0
  let mid := ∑ x ∈ s, if idx x=i then wt x else 0
  let hi := ∑ x ∈ s, if i < idx x then B^(idx x - (i+1))*wt x else 0
  have decomp : pack B s idx wt = low + B^i*(mid+B*hi) := by
    simp only [pack,low,mid,hi,mul_add,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro x _
    rcases lt_trichotomy (idx x) i with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    · simp only [h.not_gt,h.ne',h,if_false,if_true,zero_add,mul_zero]
      rw [← mul_assoc,← mul_assoc,← pow_succ,← pow_add]
      rw [Nat.add_sub_of_le h]
  have ml : mid < B := by
    apply lt_of_le_of_lt _ small
    apply sum_le_sum; intro x _; split <;> omega
  have ll : low < B^i := by
    cases i with
    | zero => simp [low]
    | succ i =>
      have upper : low ≤ B^i * ∑ x ∈ s, wt x := by
        rw [mul_sum]; apply sum_le_sum; intro x _
        split_ifs with h
        · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right bp (by omega))
        · omega
      exact lt_of_le_of_lt upper (by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left small (pow_pos bp _))
  rw [decomp,Nat.add_mul_div_left _ _ (pow_pos bp _),Nat.div_eq_of_lt ll,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ml,sum_filter]
end WeightedChains.DThree.FibreRadix
