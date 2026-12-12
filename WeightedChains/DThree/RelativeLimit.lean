import WeightedChains.DThree.ErasedBlock
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform choice of mask blocks for lists with linear slack

For a fixed positive integer a, use a blocks and omit at most a-1 bits.
The antidiagonal separation is floor(k/a) + 1. This gives a collision
coefficient at most 1/k^8 for every pair with the specified margins.
-/
namespace WeightedChains.DThree.MaskExpansion
open Finset Real Filter
noncomputable section

private theorem absorb (a M : ℕ) (ha : 0 < a) (hm : 0 < M) :
    ∀ᶠ k : ℕ in atTop, 2*a*k^8 ≤ 2^(k/M) := by
  let C := 2*a*(2*M)^8
  have cp : (0:ℝ) < C := by unfold C; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1:ℝ) < 2)).eventually
      (gt_mem_nhds (one_div_pos.mpr cp)))
  filter_upwards [eventually_ge_atTop ((N+1)*M)] with k hk
  let p := k/M
  have hp : N+1 ≤ p := (Nat.le_div_iff_mul_le hm).mpr hk
  have h : (p:ℝ)^8/2^p < 1/C := hN p (by omega)
  have aux := (div_lt_div_iff₀ (show (0:ℝ)<2^p by positivity) cp).mp h
  rw [one_mul,mul_comm] at aux
  have large : C*p^8 ≤ 2^p := by exact_mod_cast aux.le
  have le : k ≤ 2*M*p := by
    have := Nat.lt_div_mul_add (a := k) hm
    change k < p*M + M at this
    nlinarith
  calc
    _ ≤ 2*a*(2*M*p)^8 := by gcongr
    _ = C*p^8 := by unfold C; ring
    _ ≤ _ := large

private theorem exponential {a k m p L : ℕ} (ha : 0 < a) (hk : 0 < k) (hm : m ≤ k)
    (loss : (m-(L-p)*a)*(4*a^2) ≤ k) (low : (L-p)*a ≤ m) :
    2^m * exp ((m:ℝ)*(2/a)^2/8 - (2/a)*(k/a+1 : ℕ)/2) <
      ((↑(2^(L-p) : ℕ)) : ℝ)^a := by
  let b := (L-p)*a
  have pos : (0:ℝ) < a := by positivity
  have lk : (0:ℝ) < k := by positivity
  have hkm : (m:ℝ) ≤ k := by exact_mod_cast hm
  have rem : ((m:ℝ) - b)*(4*(a:ℝ)^2) ≤ k := by
    rw [← Nat.cast_sub (show b ≤ m from low)]
    exact_mod_cast loss
  have step : (k:ℝ) ≤ ((k/a+1 : ℕ):ℝ)*a := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (k/a)) |>.le
  have logtwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have lb : (b:ℝ) ≤ m := by exact_mod_cast low
  push_cast only [Nat.cast_pow,Nat.cast_ofNat]
  rw [← pow_mul, ← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul,
    ← exp_nat_mul, ← exp_add, exp_lt_exp]
  simp only [exp_log (by norm_num : (0:ℝ) < 2)]
  change _ < (b:ℝ) * log 2
  apply lt_of_le_of_lt (b := (m:ℝ)*log 2 + ((k:ℝ)*(2/a)^2/8 -
    (2/a)*((k/a+1 : ℕ):ℝ)/2))
  · gcongr
  have loss' : ((m:ℝ)*log 2 - b*log 2)*(4*(a:ℝ)^2) ≤ k := by
    rw [← sub_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (sub_nonneg.mpr lb) logtwo) (by positivity)) rem
  field_simp
  nlinarith only [loss',step,lk]

theorem plans (a : ℕ) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, k ≤ 4*m → m ≤ k →
      ∃ P : Plan m, P.s = k/a+1 ∧ (∀ J ∈ P.blocks, J.card = m/a) ∧
        2 * P.factor * k^8 ≤ 2^m := by
  let M := 16*a^3
  have hm : 0 < M := by unfold M; positivity
  filter_upwards [absorb a M ha hm,eventually_ge_atTop M] with k hk lower
  intro m small big
  let p := k/M
  let L := m/a
  have hp : 1 ≤ p := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  have lp : p*M ≤ k := Nat.div_mul_le_self _ _
  have pfit : p ≤ L := by
    have large : 4*a ≤ M := by unfold M; nlinarith [Nat.pow_le_pow_right ha (by omega : 1 ≤ 3)]
    have := Nat.mul_le_mul_left p large
    exact (Nat.le_div_iff_mul_le ha).mpr (by nlinarith)
  obtain ⟨blocks,len,dis,size⟩ := ProjectionEntropy.exists_disjoint_blocks
    (show a*L ≤ m from Nat.mul_div_le ..)
  have low : (L-p)*a ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans (Nat.div_mul_le_self ..)
  have loss : (m-(L-p)*a)*(4*a^2) ≤ k := by
    have gap : m < L*a+a := Nat.lt_div_mul_add ha
    have lim : m-(L-p)*a ≤ (p+1)*a := by rw [Nat.sub_mul,add_mul]; omega
    refine le_trans (Nat.mul_le_mul_right _ lim) (le_trans ?_ lp)
    calc
      _ ≤ (p+p)*a*(4*a^2) := by gcongr
      _ ≤ p*M := by unfold M; nlinarith [Nat.zero_le (p*a^3)]
  have sm := exponential ha (lt_of_lt_of_le hm lower) big loss low
  let P : Plan m := ⟨k/a+1,2^(L-p),2/a,blocks,dis,by positivity,by positivity,
    by rw [len]; exact sm⟩
  refine ⟨P,rfl,size,?_⟩
  have lm : L ≤ m := Nat.div_le_self _ _
  have factor : P.factor = a * 2^(m-p) := by
    have h : (blocks.map fun J ↦ 2^(L-p) * 2^Jᶜ.card) =
        blocks.map (fun _ ↦ (2:ℕ)^(m-p)) := by
      apply List.map_congr_left
      intro J hj
      rw [card_compl,Fintype.card_fin,size J hj,← pow_add,show L-p+(m-L)=m-p by omega]
    change (blocks.map fun J ↦ 2^(L-p) * 2^Jᶜ.card).sum = _
    rw [h,List.map_const',len,List.sum_replicate,smul_eq_mul]
  rw [factor]
  calc
    _ = 2*a*k^8 * 2^(m-p) := by ring
    _ ≤ 2^p * 2^(m-p) := Nat.mul_le_mul_right _ hk
    _ = _ := by rw [← pow_add,show p+(m-p)=m by omega]

end
end WeightedChains.DThree.MaskExpansion

namespace WeightedChains.DThree.RelativeOrbit
open WeightedChains.Cube Diagonal LabelledOrbitBound MaskExpansion Finset Filter
open TriangleCoupling (WordConflict)
noncomputable section
variable {n k a : ℕ} {C S : Finset ℕ} {p : ℕ → Word n}

/-- Either a conflict already holds, or one end has enough space
on the peak side to allow the erasure of a block of path slots. -/
def GoodPair (k a : ℕ) (C : Finset ℕ) (p : ℕ → Word n) (x y : Word n) : Prop :=
  WordConflict k x y ∨ (x ≤ y ∧ x ≠ y ∧ k ≤ 4 * typeDistance x y ∧
    typeDistance x y + 2*(k/a) ≤ k ∧
    (Room k (3*(typeDistance x y/a)) C p x ∨ Room k (3*(typeDistance x y/a)) C p y))

structure Geometry (k a : ℕ) (C S : Finset ℕ) (p : ℕ → Word n) : Prop where
  sub : C ⊆ S
  clique : Clique k C p
  size : S.card ≤ 3*k+1
  pairs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    GoodPair k a C p (p i) (p j) ∨ GoodPair k a C p (p j) (p i)

private theorem make_pair (hk : 4 ≤ k) (cl : Clique k C p)
    (avail : ∀ m : ℕ, k ≤ 4*m → m ≤ k →
      ∃ P : Plan m, P.s = k/a+1 ∧ (∀ J ∈ P.blocks, J.card = m/a) ∧
        2 * P.factor * k^8 ≤ 2^m)
    {x y : Word n} (good : GoodPair k a C p x y) : Pair k C p x y (1/(k:ℝ)^8) := by
  rcases good with direct|⟨le,ne,small,fit,wide⟩
  · exact Pair.direct direct
  have count : Fintype.card (PathRealization.Paths x y) = typeDistance x y :=
    PathRealization.card_paths le
  rw [←count] at small fit wide
  obtain ⟨P,step,sizes,cheap⟩ := avail _ small (by omega)
  refine pair_of_room cl le ne P ?_ ?_ ?_
  · simpa only [←count,step,Nat.add_sub_cancel] using fit
  · have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [←count,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast cheap
  · intro J hj
    rwa [sizes J hj]

theorem rows (a : ℕ) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {C S : Finset ℕ} {p : ℕ → Word n},
      Geometry k a C S p → ∃ T : Row n k, T.peaks = C ∧ T.sites = S ∧
        T.word = p ∧ T.slack = 1/(k:ℝ)^4 := by
  filter_upwards [plans a ha,eventually_ge_atTop 4] with k avail hk
  intro n C S p geo
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have budget : (((univ : Finset ↥S).offDiag.card : ℕ) : ℝ) * (1/(k:ℝ)^8) ≤ 1/(k:ℝ)^4 := by
    have small : S.card ≤ k^2 := by nlinarith [geo.size]
    have bound : (univ : Finset ↥S).offDiag.card ≤ k^4 := by
      rw [offDiag_card,card_univ,Fintype.card_coe,show k^4=k^2*k^2 by ring]
      exact (Nat.sub_le ..).trans (Nat.mul_le_mul small small)
    calc
      _ ≤ (k:ℝ)^4 * (1/(k:ℝ)^8) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast bound) (by positivity)
      _ = _ := by field_simp
  refine ⟨⟨S,C,p,geo.sub,geo.clique,1/(k:ℝ)^8,1/(k:ℝ)^4,by positivity,by positivity,
    budget,?_⟩,rfl,rfl,rfl,rfl⟩
  intro i hi j hj ne
  exact (geo.pairs i hi j hj ne).imp (make_pair hk geo.clique avail) (make_pair hk geo.clique avail)

/-- Uniform relative bound. The coefficient is independent of the number
of coordinates and of the labelled separated family being tested. -/
theorem relative_list (a : ℕ) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {C S : Finset ℕ} {p : ℕ → Word n},
      Geometry k a C S p → ∀ {B : Finset (Word n)}, KSeparated (B : Set (Word n)) k →
      (∑ i ∈ S \ C, BandTransport.avg B (p i)) ≤
        (1 + 1/(k:ℝ)^4) * (1 - ∑ i ∈ C, BandTransport.avg B (p i)) := by
  filter_upwards [rows a ha] with k h
  intro n C S p geo B sep
  obtain ⟨T,rfl,rfl,rfl,sl⟩ := h geo
  rw [←sl,←div_le_iff₀' (show 0 < 1+T.slack by linarith [T.nonneg])]
  exact le_sub_iff_add_le'.mpr (T.charge_le_one sep)

end
end WeightedChains.DThree.RelativeOrbit
