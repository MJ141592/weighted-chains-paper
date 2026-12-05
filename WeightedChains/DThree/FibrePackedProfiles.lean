import WeightedChains.DThree.FibreTypes
import WeightedChains.DThree.FibreRadix

/-! A carry-free convolution of four-part multiplicity profiles. The first
coordinate selects a packed row and the next two coordinates give its digit
address. The two input masses determine the fourth coordinate of the sum. -/

namespace WeightedChains.DThree.FibrePackedProfiles
open FibreTypes Finset

def address (stride : ℕ) (t : Counts) : ℕ := stride * t 1 + t 2

def slice (B stride n a : ℕ) (w : Counts → ℕ) : ℕ :=
  ∑ t ∈ profiles n, if t 0 = a then B^(address stride t) * w t else 0

def multiply (B k m a : ℕ) (w z : Counts → ℕ) : ℕ :=
  ∑ i ∈ range (k+1), if i ≤ a then
    slice B (k+m+1) k i w * slice B (k+m+1) m (a-i) z else 0

theorem profile_total {n : ℕ} {t : Counts} (ht : t ∈ profiles n) :
    t 0 + t 1 + t 2 + t 3 = n :=
  (Fin.sum_univ_four t).symm.trans (mem_filter.mp ht).2

private theorem mem_profiles {n : ℕ} {u : Counts} (h : u 0 + u 1 + u 2 + u 3 = n) :
    u ∈ profiles n := by
  apply mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun i ↦ mem_range.mpr ?_),?_⟩
  · fin_cases i <;> dsimp <;> omega
  · exact (Fin.sum_univ_four u).trans h

/-- A uniform upper bound on coefficients bounds their total without
enumerating the four-dimensional product underlying `profiles`. -/
theorem sum_bound {n C : ℕ} (f : Counts → ℕ) (h : ∀ t ∈ profiles n, f t ≤ C) :
    ∑ t ∈ profiles n, f t ≤ (n+1)^4 * C := by
  have card_bound : (profiles n).card ≤ (n+1)^4 := by
    unfold profiles
    refine (card_filter_le ..).trans_eq ?_
    simp [Fintype.card_piFinset]
  calc
    _ ≤ ∑ _t ∈ profiles n, C := sum_le_sum h
    _ = (profiles n).card * C := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ card_bound

attribute [local irreducible] profiles

private theorem multiply_eq (B k m a : ℕ) (w z : Counts → ℕ) :
    multiply B k m a w z = ∑ u ∈ profiles k, ∑ v ∈ profiles m,
      if u 0 + v 0 = a then B^(address (k+m+1) u + address (k+m+1) v) * (w u * z v)
      else 0 := by
  let term (i : ℕ) (u v : Counts) :=
    if i ≤ a ∧ u 0 = i ∧ v 0 = a-i then
      B^(address (k+m+1) u + address (k+m+1) v) * (w u * z v) else 0
  have expand : multiply B k m a w z =
      ∑ i ∈ range (k+1), ∑ u ∈ profiles k, ∑ v ∈ profiles m, term i u v := by
    unfold multiply
    apply sum_congr rfl
    intro i _
    by_cases hi : i ≤ a
    · rw [if_pos hi]
      unfold slice
      rw [sum_mul]
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      by_cases h : u 0 = i <;> by_cases h' : v 0 = a-i <;>
        simp [term,hi,h,h',pow_add]
      ring
    · simp [term,hi]
  rw [expand,sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have ins : u 0 ∈ range (k+1) := mem_range.mpr (by have := profile_total hu; omega)
  rw [sum_eq_single_of_mem (u 0) ins]
  · by_cases eq : u 0 + v 0 = a
    · rw [if_pos eq]
      exact if_pos ⟨by omega,rfl,by omega⟩
    · rw [if_neg eq]
      apply if_neg
      omega
  · intro i _ ne
    apply if_neg
    exact fun h ↦ ne h.2.1.symm

private theorem unpack {k m : ℕ} {t u v : Counts}
    (ht : t ∈ profiles (k+m)) (hu : u ∈ profiles k) (hv : v ∈ profiles m)
    (zero : u 0 + v 0 = t 0) (addr : address (k+m+1) u + address (k+m+1) v = address (k+m+1) t) :
    u+v = t := by
  have ht' := profile_total ht
  have hu' := profile_total hu
  have hv' := profile_total hv
  have left : u 2 + v 2 < k+m+1 := by omega
  have right : t 2 < k+m+1 := by omega
  have h : (k+m+1) * (u 1 + v 1) + (u 2 + v 2) = (k+m+1) * t 1 + t 2 := by
    simpa only [address, Nat.mul_add, add_assoc, add_left_comm, add_comm] using addr
  have e₂ := congrArg (· % (k+m+1)) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at e₂
  have e₁ := Nat.mul_left_cancel (show 0 < k+m+1 by omega)
    (Nat.add_right_cancel (e₂ ▸ h))
  have e₃ : u 3 + v 3 = t 3 := by omega
  funext d
  change u d + v d = t d
  fin_cases d
  exacts [zero,e₁,e₂,e₃]

private theorem difference {k m : ℕ} {t u : Counts}
    (ht : t ∈ profiles (k+m)) (hu : u ∈ profiles k) (le : u ≤ t) : t-u ∈ profiles m := by
  have mass : (∑ i, (t-u) i) + (∑ i, u i) = ∑ i, t i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (le i)
  rw [(Fin.sum_univ_four u).trans (profile_total hu),
    (Fin.sum_univ_four t).trans (profile_total ht)] at mass
  exact mem_profiles ((Fin.sum_univ_four (t-u)).symm.trans
    (Nat.add_right_cancel (mass.trans (Nat.add_comm k m))))

/-- One packed digit is the complete coefficient of the profile convolution.
The stride `k+m+1` separates all possible second-coordinate sums, and the
total weight hypothesis prevents digits from carrying in base `B`. -/
theorem extract {B k m : ℕ} (w z : Counts → ℕ)
    (small : (∑ u ∈ profiles k, w u) * (∑ v ∈ profiles m, z v) < B)
    (t : Counts) (ht : t ∈ profiles (k+m)) :
    multiply B k m (t 0) w z / B^(address (k+m+1) t) % B =
      ∑ u ∈ profiles k, if u ≤ t then w u * z (t-u) else 0 := by
  classical
  let S := (profiles k) ×ˢ (profiles m)
  let idx (p : Counts × Counts) := address (k+m+1) p.1 + address (k+m+1) p.2
  let wt (p : Counts × Counts) := if p.1 0 + p.2 0 = t 0 then w p.1 * z p.2 else 0
  have bound : ∑ p ∈ S, wt p < B := by
    apply lt_of_le_of_lt _ small
    simp only [S,sum_product]
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    dsimp [wt]
    split <;> omega
  have repr : multiply B k m (t 0) w z = FibreRadix.pack B S idx wt := by
    rw [multiply_eq]
    simp [FibreRadix.pack,S,sum_product,idx,wt,mul_ite]
  rw [repr,FibreRadix.digit_pack _ _ _ bound]
  simp only [S,sum_filter,sum_product]
  apply sum_congr rfl
  intro u hu
  by_cases good : u ≤ t
  · rw [if_pos good,sum_eq_single_of_mem (t-u) (difference ht hu good)]
    · have add (d) : u d + (t-u) d = t d := Nat.add_sub_of_le (good d)
      have addr : idx (u,t-u) = address (k+m+1) t := by
        change _ * u 1 + u 2 + (_ * (t-u) 1 + (t-u) 2) = _ * t 1 + t 2
        rw [← add 1,← add 2,Nat.mul_add]
        ac_rfl
      rw [if_pos addr]
      exact if_pos (add 0)
    · intro v hv ne
      by_cases addr : idx (u,v) = address (k+m+1) t <;> simp [addr,wt]
      intro first
      have eq := unpack ht hu hv first addr
      apply False.elim (ne ?_)
      funext d
      have := congrFun eq d
      change u d + v d = t d at this
      change v d = t d - u d
      omega
  · rw [if_neg good]
    apply sum_eq_zero
    intro v hv
    by_cases addr : idx (u,v) = address (k+m+1) t <;> simp [addr,wt]
    intro first
    have eq := unpack ht hu hv first addr
    apply False.elim (good ?_)
    intro d
    have := congrFun eq d
    change u d + v d = t d at this
    change u d ≤ t d
    omega

end WeightedChains.DThree.FibrePackedProfiles
