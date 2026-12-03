import WeightedChains.DThree.Diagonal.MiddleFlow
import WeightedChains.DThree.HighDigits

/-! Quantitative antichain bounds on the small faces left after repeated slicing. -/

namespace WeightedChains.DThree.DeepFaces
open WeightedChains.Cube WeightedChains.DThree.Diagonal Finset
noncomputable section

/-- A hole in the set of peak ranks costs the relative gap to the next
rank. This form works for one peak and for two peaks sharing a width. -/
theorem terminal_loss {n : ℕ} (F : Finset (Word n)) (af : antichain F)
    (peak : Word n → Prop) [DecidablePred peak] {w v h : ℝ}
    (hw : 0 < w) (hv : 0 ≤ v) (vw : v ≤ w)
    (on : ∀ x ∈ F, peak x → size n (rank x) = w)
    (off : ∀ x ∈ F, ¬peak x → size n (rank x) ≤ v)
    (missing : ((F.filter peak).card : ℝ)+h ≤ w) :
    h*(w-v)/w ≤ w-F.card := by
  have point (x) (hx : x ∈ F) :
      (1:ℝ) ≤ v*(1/size n (rank x))+(if peak x then (w-v)/w else 0) := by
    by_cases p : peak x
    · rw [if_pos p,on x hx p]
      field_simp [hw.ne']
      linarith
    · rw [if_neg p,add_zero,mul_one_div]
      exact (le_div_iff₀ (size_pos_of_word x)).mpr (by simpa using off x hx p)
  have total := sum_le_sum point
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,sum_ite] at total
  have small := mul_le_mul_of_nonneg_left (lym F af) hv
  have gap := mul_le_mul_of_nonneg_right missing (div_nonneg (sub_nonneg.mpr vw) hw.le)
  have cancel : w*((w-v)/w) = w-v := by field_simp
  rw [cancel] at gap
  rw [mul_div_assoc]
  linarith

private def widthCalc (n r : ℕ) : ℕ :=
  ∑ u ∈ range (n+1), n.choose u * ∑ v ∈ range (n+1),
    n.choose v * (if u+2*v=r then 1 else 0)

private theorem width_eq (n r : ℕ) : size n r = (widthCalc n r : ℕ) := by
  rw [card_size]
  congr 1
  rw [rankLayer,card_filter]
  exact HighDigits.bit_count n (fun s _ ↦ if s=r then 1 else 0)

private theorem even_width : size 10 15=116304 := by
  have h := width_eq 10 15
  rw [show widthCalc 10 15 = 116304 by rfl] at h
  exact_mod_cast h

private theorem even_second : size 10 14=112035 := by
  have h := width_eq 10 14
  rw [show widthCalc 10 14 = 112035 by rfl] at h
  exact_mod_cast h

private theorem ascending (n : ℕ) (a b : ℤ) (hb : 2*b ≤ 3*(n:ℤ)+1) (h : a ≤ b) :
    size n a ≤ size n b := by
  obtain ⟨j,hj⟩ := Int.le.dest h
  subst b
  induction j with
  | zero => simp
  | succ j ih =>
    apply (ih (by omega) (by omega)).trans
    simpa only [Nat.cast_succ,add_assoc] using size_up n (a+j) (by omega)

private theorem outside_even {z : ℤ} (ne : z ≠ 15) : size 10 z ≤ size 10 14 := by
  by_cases h : z ≤ 14
  · exact ascending 10 z 14 (by omega) h
  · rw [← size_symm 10 z]
    exact ascending 10 _ _ (by omega) (by omega)

theorem ten_central_card : (rankLayer 10 15).card=116304 := by
  have h := (card_size 10 15).symm.trans even_width
  exact_mod_cast h

/-- Missing 360 of the central words on a ten-coordinate face costs
at least fourteen whole words. -/
theorem even_terminal {F : Finset (Word 10)} (af : antichain F)
    (holes : (F.filter (fun x ↦ rank x=15)).card+360 ≤ 116304) :
    F.card+14 ≤ 116304 := by
  have loss := terminal_loss F af (fun x ↦ rank x=15)
    (w := 116304) (v := 112035) (h := 360) (by norm_num) (by norm_num) (by norm_num)
    (fun x _ p ↦ by rw [p]; exact even_width)
    (fun x _ np ↦ (outside_even (z := (rank x : ℤ)) (by omega)).trans even_second.le)
    (by exact_mod_cast holes)
  by_contra! bad
  have realBad : 116291 ≤ (F.card : ℝ) := by exact_mod_cast (show 116291 ≤ F.card by omega)
  linarith


private theorem sum_peak {n : ℕ} (F : Finset (Word n)) (r : ℕ) :
    total r (ind F) = ((F.filter (fun x ↦ rank x=r)).card : ℝ) := by
  rw [total,← sum_filter]
  simp only [ind,sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply congrArg card
  ext x
  simp [and_comm]

/-- Missing 360 of the indicated middle edges forces a loss of at least
four in the eleven-coordinate odd terminal face. -/
theorem odd_terminal {F : Finset (Word 11)} (af : antichain F) (i : Fin 11)
    (holes : 360 ≤ (omitted i 1 2 15 F).card) : F.card+4 ≤ 440484 := by
  have sep : KSeparated (F : Set (Word 11)) 5 :=
    fun hx hy ord ne ↦ (ne (af hx hy ord)).elim
  have flow := omitted_weight_le (k := 5) (by norm_num) F sep i 1 2 rfl
  change (size 10 15-size 10 17)*((omitted i 1 2 15 F).card : ℝ) ≤
    size 10 15*(size 11 16-total 16 (ind F)-total 17 (ind F)) at flow
  have num (n r z : ℕ) (eq : widthCalc n r=z) : size n (r:ℤ) = z := by rw [width_eq,eq]
  have s17 : size 10 17=100110 := num 10 17 100110 rfl
  have s16 : size 11 16=440484 := num 11 16 440484 rfl
  have s15 : size 11 15=411334 := num 11 15 411334 rfl
  have sh : size 11 17=440484 := num 11 17 440484 rfl
  rw [even_width,s17,s16] at flow
  have f16 := sum_peak F 16
  have f17 := sum_peak F 17
  norm_num only [Nat.cast_ofNat] at f16 f17
  rw [f16,f17] at flow
  have peakCard : (F.filter fun x ↦ rank x=16 ∨ rank x=17).card =
      (F.filter fun x ↦ rank x=16).card + (F.filter fun x ↦ rank x=17).card := by
    rw [filter_or,card_union_of_disjoint]
    exact disjoint_filter.mpr fun x _ h j ↦ by omega
  have bound : ((F.filter fun x ↦ rank x=16 ∨ rank x=17).card : ℝ)+
      (116304-100110)/116304*360 ≤ 440484 := by
    rw [peakCard,Nat.cast_add]
    have q : (360:ℝ) ≤ (omitted i 1 2 15 F).card := by exact_mod_cast holes
    linarith
  have loss := terminal_loss F af (fun x ↦ rank x=16 ∨ rank x=17)
    (w := 440484) (v := 411334) (by norm_num) (by norm_num) (by norm_num)
    (fun x _ p ↦ by rcases p with h|h <;> rw [h]; exact s16; exact sh)
    (fun x _ p ↦ by
      by_cases h : rank x ≤ 15
      · exact (ascending 11 _ 15 (by norm_num) (by exact_mod_cast h)).trans s15.le
      · rw [← size_symm 11 (rank x)]
        exact (ascending 11 _ 15 (by norm_num) (by omega)).trans s15.le) bound
  by_contra! h
  have bad : 440481 ≤ (F.card : ℝ) := by exact_mod_cast (show 440481 ≤ F.card by omega)
  linarith

end
end WeightedChains.DThree.DeepFaces
