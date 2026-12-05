import WeightedChains.DThree.FiveStabilityLines
import WeightedChains.DThree.PathPolynomial.Estimates
import WeightedChains.DThree.Diagonal.Band

/-! Weighted local recognition and contraction on the complementary coordinates. -/

namespace WeightedChains.DThree.FiveStability

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Diagonal Finset
noncomputable section

/-- Weights on a (k+1)-box whose mass drops by δ on a non-residue trace. -/
structure BoxRecognition (k : ℕ) (δ : ℝ) where
  weight : Word (k+1) → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  le_one : ∀ x, weight x ≤ 1
  reference : ℝ
  residue : ∀ r : Phase k, ∑ x ∈ family (k+1) k r, weight x = reference
  bound : ∀ S : Finset (Word (k+1)), KSeparated (S : Set (Word (k+1))) k →
    ∑ x ∈ S, weight x ≤ reference
  gap : ∀ S : Finset (Word (k+1)), KSeparated (S : Set (Word (k+1))) k →
    (∀ r, S ≠ family (k+1) k r) → (∑ x ∈ S, weight x) + δ ≤ reference

private def sectionAt {a b n : ℕ} (F : Blocks a b n) (B : Finset (Word n)) (v : Word b) :=
  univ.filter fun u ↦ F.equiv (u,v) ∈ B

private theorem section_sep {a b n k : ℕ} (F : Blocks a b n) (B : Finset (Word n))
    (hB : KSeparated (B : Set (Word n)) k) (v : Word b) : KSeparated (sectionAt F B v : Set (Word a)) k := by
  intro x y hx hy hxy ne
  have h := hB (mem_filter.mp hx).2 (mem_filter.mp hy).2 ((F.le_iff ..).mpr ⟨hxy,le_rfl⟩)
    (fun e ↦ ne (congrArg Prod.fst (F.equiv.injective e)))
  simpa only [F.dist_eq,Eventual.dist_self,Nat.add_zero] using h

private theorem good_of_section {k m : ℕ} {B : Finset (Word (k+(m+1)))} (i : Fin (m+1))
    (y : Word m) (r : Phase k) (h : sectionAt (special k m i) B y = family (k+1) k r) :
    GoodLine B i y := by
  let F := special k m i
  refine ⟨r+phase k y,fun t u ↦ ?_⟩
  let v : Word (k+1) := (0 : Fin (k+1)).insertNth t u
  rw [← special_insert i t u y]
  have hm : F.equiv (v,y) ∈ B ↔ phase k v = r := by
    have e : v ∈ sectionAt F B y ↔ phase k v = r := by rw [h,mem_family]
    simpa [sectionAt] using e
  change (F.equiv (v,y) ∈ B ↔ _)
  rw [hm]
  unfold phase
  rw [F.rank_eq,Nat.cast_add,add_left_inj]

private theorem box_loss {k m : ℕ} {δ : ℝ} (R : BoxRecognition k δ)
    (B : Finset (Word (k+(m+1)))) (hB : KSeparated (B : Set (Word (k+(m+1)))) k) (r : Phase k)
    (i : Fin (m+1)) (y : Word m) :
    ∑ u, R.weight u * excess B k r ((special k m i).equiv (u,y)) ≤ -δ * bad B i y := by
  classical
  let F := special k m i
  let S := sectionAt F B y
  let p := r - phase k y
  have his (u : Word (k+1)) : phase k (F.equiv (u,y)) = r ↔ phase k u = p := by
    unfold p phase
    rw [F.rank_eq,Nat.cast_add,eq_sub_iff_add_eq]
  have hm (u : Word (k+1)) : F.equiv (u,y) ∈ B ↔ u ∈ S := by simp [S,sectionAt]
  have eqsum : ∑ u, R.weight u * excess B k r (F.equiv (u,y)) =
      (∑ u ∈ S, R.weight u) - R.reference := by
    rw [← R.residue p]
    simp only [excess,mark,hm,his,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
      ← sum_filter,family]
    simp
  change ∑ u, R.weight u * excess B k r (F.equiv (u,y)) ≤ _
  rw [eqsum]
  have sep : KSeparated (S : Set (Word (k+1))) k := section_sep F B hB y
  by_cases good : GoodLine B i y
  · rw [bad,if_pos good,mul_zero]
    exact sub_nonpos.mpr (R.bound S sep)
  · rw [bad,if_neg good,mul_one]
    have hg := R.gap S sep (fun t e ↦ good (good_of_section i y t e))
    linarith

/-- A local deficit δ and complementary contraction e identify the extremizers
once the width and the number of outside coordinates meet the sharp criterion. -/
theorem eq_residue_of_box {k m : ℕ} {δ W e : ℝ} (R : BoxRecognition k δ)
    (hδ : 0 < δ) (hW : 0 ≤ W) (he : 0 ≤ e) (hc : Contracts k m e)
    (small : W * (3*((m:ℝ)+1)+4) * e < δ)
    (B : Finset (Word (k+(m+1)))) (hB : KSeparated (B : Set (Word (k+(m+1)))) k)
    (width : ∀ z : Word (m+1), ∑ u, mark (· ∈ B) ((standard k (m+1)).equiv (u,z)) ≤ W)
    (best : ∀ r, (family (k+(m+1)) k r).card ≤ B.card) :
    ∃ r, B = family (k+(m+1)) k r := by
  classical
  obtain ⟨r,recognition⟩ := line_stability B hW width
  let g := excess B k r
  let P := ∑ x, max (g x) 0
  let b (i : Fin (m+1)) := ∑ y, bad B i y
  let l := (m:ℝ)+1
  let c := W * (3*l + 4)
  have hc₀ : 0 ≤ c := by dsimp [c,l]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have total : 0 ≤ ∑ x, g x := by
    rw [show g = excess B k r from rfl,excess_total]
    exact sub_nonneg.mpr (by exact_mod_cast best r)
  have pay (i : Fin (m+1)) : δ * b i ≤ e * P := by
    let F := special k m i
    have reserved := PathPolynomial.reserve_weighted F he hc g (excess_admissible hB r)
      R.weight R.nonneg R.le_one
    have loss := sum_le_sum (s := univ) (fun y _ ↦ box_loss R B hB r i y)
    change (∑ y, ∑ u, R.weight u * g (F.equiv (u,y))) ≤ _ at loss
    rw [← mul_sum,sum_comm] at loss
    simp_rw [← mul_sum] at loss
    change _ ≤ -δ * b i at loss
    change _ ≤ _ + e*P at reserved
    linarith
  have hall : δ * (∑ i, b i) ≤ l * (e*P) := by
    simpa [l,← mul_sum] using sum_le_sum (s := univ) (fun i _ ↦ pay i)
  have zero : P ≤ 0 := by
    by_contra! hp
    change l*P ≤ c*(∑ i, b i) at recognition
    have upper : δ*(l*P) ≤ c*(l*(e*P)) := calc
      _ ≤ δ*(c*(∑ i, b i)) := mul_le_mul_of_nonneg_left recognition hδ.le
      _ = c*(δ*(∑ i, b i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hall hc₀
    have lower := mul_lt_mul_of_pos_right (show c*e < δ from small) (mul_pos hl hp)
    linarith only [upper,lower]
  have sub : B ⊆ family _ k r := by
    intro x hx
    by_contra hn
    have hxg : g x = 1 := by simp [g,excess,mark,hx,mem_family.mpr.mt hn]
    have single := single_le_sum (s := univ) (fun z _ ↦ le_max_right (g z) 0) (mem_univ x)
    change max (g x) 0 ≤ P at single
    rw [hxg] at single
    linarith [le_max_left (1:ℝ) 0]
  exact ⟨r,eq_of_subset_of_card_le sub (best r)⟩

/-- The largest level of the five-dimensional cube has 155 points. -/
theorem five_peak (x : Word 5) : size 5 (rank x) ≤ 155 := by
  have middle : size 5 7 = 155 := by norm_num [size_step,size_zero]
  have rise (r : ℕ) : r ≤ 7 → size 5 (r : ℕ) ≤ size 5 7 := by
    intro hr
    have mono := monotoneOn_of_le_succ (f := fun j : ℕ ↦ size 5 (j : ℕ))
      (s := Set.Icc 0 7) Set.ordConnected_Icc (fun j _ _ h ↦ by
        have hj : j+1 ≤ 7 := h.2
        change size 5 (j : ℤ) ≤ size 5 ((j+1 : ℕ) : ℤ)
        simpa only [Nat.cast_succ] using size_up 5 j (by omega))
    exact mono ⟨Nat.zero_le _,hr⟩ ⟨by norm_num,le_rfl⟩ hr
  by_cases lo : rank x ≤ 7
  · exact (rise _ lo).trans middle.le
  · have top := rank_le x
    have h := rise (15-rank x) (by omega)
    rw [Nat.cast_sub (by omega : rank x ≤ 15),show ((15:ℕ):ℤ) = 3*(5:ℤ) by norm_num,
      ← Nat.cast_ofNat (R := ℤ) (n := 5),size_symm] at h
    exact h.trans middle.le

theorem five_width {m : ℕ} (B : Finset (Word (5+m))) (hB : KSeparated (B : Set (Word (5+m))) 5)
    (z : Word m) : ∑ u, mark (· ∈ B) ((standard 5 m).equiv (u,z)) ≤ 155 := by
  let F := standard 5 m
  let S := sectionAt F B z
  have sep : KSeparated (S : Set (Word 5)) 5 := section_sep F B hB z
  have anti : antichain S := by
    intro x hx y hy h
    by_contra ne
    exact (not_lt_of_ge (by simpa [hammingDistance] using card_le_univ (differingCoordinates x y)))
      (sep hx hy h ne)
  have width := antichain_loss S anti (fun _ ↦ False) (w := 155) (g := 0)
    (by norm_num) (by norm_num) (fun x _ ↦ five_peak x) (fun _ _ hf ↦ hf.elim)
  have hm : (∑ u, mark (· ∈ B) (F.equiv (u,z))) = (S.card : ℝ) := by
    simp [mark,S,sectionAt]
  change (∑ u, mark (· ∈ B) (F.equiv (u,z))) ≤ _
  rw [hm]
  simpa using width

end
end WeightedChains.DThree.FiveStability
