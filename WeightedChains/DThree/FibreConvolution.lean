import WeightedChains.DThree.FibreConvolutionDefs
import WeightedChains.DThree.FibreRadix

/-! Identification of the packed integer convolution with the active-type prices. -/
namespace WeightedChains.DThree.FibreConvolution
open WeightedChains.DThree.FibreTypes Finset

private theorem total {n : ℕ} {t : Counts} (ht : t ∈ profiles n) :
    t 0 + t 1 + t 2 + t 3=n := by
  simpa [Fin.sum_univ_four] using (mem_filter.mp ht).2

private theorem valid {n : ℕ} {u : Counts} (h : u 0+u 1+u 2+u 3=n) : u∈profiles n := by
  apply mem_filter.mpr; refine ⟨Fintype.mem_piFinset.mpr (fun i ↦ mem_range.mpr ?_),?_⟩
  · fin_cases i <;> dsimp <;> omega
  · simpa [Fin.sum_univ_four] using h

attribute [local irreducible] profiles base

private theorem multiply_eq (a : ℕ) (z : Counts → ℕ) :
    multiply a z = ∑ u ∈ profiles 10, ∑ v ∈ profiles 90,
      if u 0+v 0=a then base^(address u+address v)*(activeWeight u*z v) else 0 := by
  let term (i : ℕ) (u v : Counts) :=
    if i ≤ a ∧ u 0=i ∧ v 0=a-i then base^(address u+address v)*(activeWeight u*z v) else 0
  have expand : multiply a z =
      ∑ i ∈ range 11, ∑ u ∈ profiles 10, ∑ v ∈ profiles 90, term i u v := by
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
    · simp [hi,term]
  rw [expand]
  rw [sum_comm]; apply sum_congr rfl; intro u hu
  rw [sum_comm]; apply sum_congr rfl; intro v _
  have ins : u 0∈range 11 := mem_range.mpr (by have := total hu; omega)
  rw [sum_eq_single_of_mem (u 0) ins]
  · by_cases eq : u 0+v 0=a
    · have l : u 0 ≤ a := by omega
      have h : v 0=a-u 0 := by omega
      rw [if_pos eq]
      exact if_pos ⟨l,rfl,h⟩
    · rw [if_neg eq]
      apply if_neg
      omega
  · intro i _ ne
    apply if_neg
    exact fun h ↦ ne h.2.1.symm


private theorem unpack (t u v : Counts) (ht : t∈profiles 100) (hu : u∈profiles 10)
    (hv : v∈profiles 90) (zero : u 0+v 0=t 0) (addr : address u+address v=address t) :
    u+v=t := by
  have h₁ := total (n:=100) ht; have h₂ := total (n:=10) hu; have h₃ := total (n:=90) hv
  unfold address at addr
  have e₂ : u 2+v 2=t 2 := by omega
  have e₁ : u 1+v 1=t 1 := by omega
  have e₃ : u 3+v 3=t 3 := by omega
  funext d
  change u d + v d = t d
  fin_cases d
  exacts [zero,e₁,e₂,e₃]

private theorem difference {t u : Counts} (ht : t∈profiles 100) (hu : u∈profiles 10)
    (h : u ≤ t) : t-u∈profiles 90 := by
  apply valid
  have htotal : (∑ i, (t-u) i) + (∑ i, u i) = ∑ i, t i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (h i)
  have hu' : ∑ i, u i = 10 := (Fin.sum_univ_four u).trans (total hu)
  have ht' : ∑ i, t i = 100 := (Fin.sum_univ_four t).trans (total ht)
  rw [hu',ht'] at htotal
  have eq : (∑ i, (t-u) i) = 90 := Nat.add_right_cancel (show (∑ i, (t-u) i) + 10 = 90 + 10 from htotal)
  exact (Fin.sum_univ_four (t-u)).symm.trans eq

/-- The ordinary base digit of a packed convolution is the sum in the
multivariate hypergeometric price, including the fourth coordinate. -/
theorem extract_price (z : Counts → ℕ)
    (small : (∑ u ∈ profiles 10, activeWeight u) * (∑ v ∈ profiles 90, z v) < base)
    (t : Counts) (ht : t∈profiles 100) :
    multiply (t 0) z / base^(address t) % base = price z t := by
  classical
  let S := (profiles 10) ×ˢ (profiles 90)
  let idx (p : Counts × Counts) := address p.1 + address p.2
  let wt (p : Counts × Counts) := if p.1 0 + p.2 0=t 0 then activeWeight p.1*z p.2 else 0
  have bound : ∑ p ∈ S, wt p < base := by
    apply lt_of_le_of_lt _ small
    simp only [S,sum_product]
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
    dsimp [wt]; split <;> omega
  have repr : multiply (t 0) z = FibreRadix.pack base S idx wt := by
    rw [multiply_eq]
    simp [FibreRadix.pack,S,sum_product,idx,wt,mul_ite]
  rw [repr,FibreRadix.digit_pack _ _ _ bound]
  simp only [S,sum_filter,sum_product,price]
  apply sum_congr rfl; intro u hu
  by_cases good : u ≤ t
  · rw [if_pos good,sum_eq_single_of_mem (t-u) (difference ht hu good)]
    · have add (d) : u d+(t-u) d=t d := Nat.add_sub_of_le (good d)
      have a₁ := add 1; have a₂ := add 2
      have addr : idx (u,t-u)=address t := by
        change 101*u 1+u 2+(101*(t-u) 1+(t-u) 2)=101*t 1+t 2
        omega
      rw [if_pos addr]
      exact if_pos (add 0)
    · intro v hv ne
      by_cases addr : idx (u,v)=address t <;> simp [addr,wt]
      intro first
      have eq := unpack t u v ht hu hv first addr
      apply False.elim (ne ?_)
      funext d
      have := congrFun eq d; change u d+v d=t d at this; change _=t d-u d; omega
  · rw [if_neg good]
    apply sum_eq_zero; intro v hv; by_cases addr : idx (u,v)=address t <;> simp [addr,wt]
    intro first
    have eq := unpack t u v ht hu hv first addr
    apply False.elim (good ?_)
    intro d
    have e := congrFun eq d
    change u d+v d=t d at e
    change u d ≤ t d
    omega

end WeightedChains.DThree.FibreConvolution
