import WeightedChains.DThree.Eventual.Stability

/-! A change of an outside digit can change the residue label only on a bad
line. Counting the three possible new digits sharpens the stability bound. -/

namespace WeightedChains.DThree.FiveStability

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section

private def fibreLabel {k l : ℕ} (B : Finset (Word (k+l))) (z : Word l) : Phase k := by
  classical
  exact if h : ∃ r, Matches B z r then h.choose else 0

private theorem fibreLabel_eq {k l : ℕ} {B : Finset (Word (k+l))} {z : Word l}
    {r : Phase k} (h : Matches B z r) : fibreLabel B z = r := by
  classical
  let hr : ∃ t, Matches B z t := ⟨r,h⟩
  rw [fibreLabel, dif_pos hr]
  obtain ⟨T,hT,_⟩ := test_through (⊥ : Word k)
  obtain ⟨u,_,hu⟩ := hT.phase_exists (r-phase k z)
  have hp : phase k ((standard k l).equiv (u,z)) = r := by
    unfold phase at *
    rw [Blocks.rank_eq,Nat.cast_add,eq_sub_iff_add_eq.mp hu]
  exact ((hr.choose_spec u).mp ((h u).mpr hp)).symm.trans hp

private def splice {l : ℕ} (j : ℕ) (z w : Word l) : Word l :=
  fun i ↦ if i.val < j then w i else z i

private def exchange {l : ℕ} (j : ℕ) : Word l × Word l ≃ Word l × Word l where
  toFun p := (splice j p.1 p.2, splice j p.2 p.1)
  invFun p := (splice j p.1 p.2, splice j p.2 p.1)
  left_inv := by rintro ⟨z,w⟩; apply Prod.ext <;> funext i <;> by_cases h : i.val < j <;> simp [splice,h]
  right_inv := by rintro ⟨z,w⟩; apply Prod.ext <;> funext i <;> by_cases h : i.val < j <;> simp [splice,h]

private theorem splice_remove {m : ℕ} (i : Fin (m+1)) (z w : Word (m+1)) :
    i.removeNth (splice (i.val+1) z w) = i.removeNth (splice i.val z w) := by
  funext j
  have hj : (i.succAbove j).val ≠ i.val := fun h ↦ Fin.succAbove_ne i j (Fin.ext h)
  simp only [Fin.removeNth_apply,splice,show (i.succAbove j).val < i.val+1 ↔
    (i.succAbove j).val < i.val by omega]

private def change {k m : ℕ} (B : Finset (Word (k+(m+1)))) (i : Fin (m+1))
    (z w : Word (m+1)) : ℝ :=
  if z i = w i then 0 else bad B i (i.removeNth (splice i.val z w))

private theorem sum_remove {m : ℕ} (i : Fin (m+1)) (G : Word m → ℝ) :
    ∑ z : Word (m+1), G (i.removeNth z) = 4 * ∑ y, G y := by
  let e := Fin.insertNthEquiv (fun _ ↦ Digit) i
  rw [← e.sum_comp (fun z ↦ G (i.removeNth z)),Fintype.sum_prod_type]
  change (∑ d : Digit, ∑ y : Word m, G (i.removeNth (i.insertNth (α := fun _ ↦ Digit) d y))) = _
  simp [Digit]

private theorem sum_change {k m : ℕ} (B : Finset (Word (k+(m+1)))) (i : Fin (m+1)) :
    ∑ w, ∑ z, change B i z w = (4:ℝ)^(m+1) * (3 * ∑ y, bad B i y) := by
  classical
  let f (w z : Word (m+1)) := if z i = w i then (0:ℝ) else bad B i (i.removeNth z)
  have hx := (exchange (l := m+1) i.val).sum_comp (fun p ↦ f p.1 p.2)
  have pair : ∑ w, ∑ z, change B i z w = ∑ w, ∑ z, f w z := by
    simpa only [Fintype.sum_prod_type,exchange,Equiv.coe_fn_mk,f,change,splice,lt_self_iff_false,
      if_false] using hx
  have fixed (z : Word (m+1)) :
      ∑ w, f w z = (3*(4:ℝ)^m) * bad B i (i.removeNth z) := by
    let e := Fin.insertNthEquiv (fun _ ↦ Digit) i
    rw [← e.sum_comp (fun w ↦ f w z),Fintype.sum_prod_type]
    change (∑ d : Digit, ∑ y : Word m,
      if z i = i.insertNth (α := fun _ ↦ Digit) d y i then (0:ℝ) else bad B i (i.removeNth z)) = _
    simp only [Fin.insertNth_apply_same,sum_const,card_univ,word_card,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_sum]
    have h : (∑ d : Digit, if z i = d then (0:ℝ) else bad B i (i.removeNth z)) =
        3 * bad B i (i.removeNth z) := by
      rw [sum_ite]
      simp [Digit,filter_ne',filter_eq',eq_comm]
    rw [h]
    ring
  rw [pair,sum_comm]
  simp_rw [fixed]
  rw [← mul_sum,sum_remove,pow_succ]
  ring

private theorem bad_nonneg {k m : ℕ} (B : Finset (Word (k+(m+1)))) (i : Fin (m+1)) (y : Word m) :
    0 ≤ bad B i y := by unfold bad; split <;> norm_num

private theorem change_nonneg {k m : ℕ} (B : Finset (Word (k+(m+1)))) (i : Fin (m+1))
    (z w : Word (m+1)) : 0 ≤ change B i z w := by
  unfold change; split
  · exact le_rfl
  · exact bad_nonneg ..

private theorem label_across {k m : ℕ} {B : Finset (Word (k+(m+1)))} (i : Fin (m+1))
    (z w : Word (m+1)) (h : change B i z w < 1) :
    fibreLabel B (splice i.val z w) = fibreLabel B (splice (i.val+1) z w) := by
  by_cases he : z i = w i
  · congr 1
    funext j
    by_cases hj : j = i
    · subst j; simp [splice,he]
    · have hji : j.val ≠ i.val := fun e ↦ hj (Fin.ext e)
      simp only [splice,show j.val < i.val+1 ↔ j.val < i.val by omega]
  · have good : GoodLine B i (i.removeNth (splice i.val z w)) := by
      by_contra hn
      simp [change,he,bad,hn] at h
    obtain ⟨r,hr⟩ := good
    have ha : Matches B (splice i.val z w) r := by
      simpa using hr (splice i.val z w i)
    have hb : Matches B (splice (i.val+1) z w) r := by
      simpa only [← splice_remove i z w,Fin.insertNth_self_removeNth] using
        hr (splice (i.val+1) z w i)
    rw [fibreLabel_eq ha,fibreLabel_eq hb]

private theorem labels_equal {k m : ℕ} {B : Finset (Word (k+(m+1)))} (z w : Word (m+1))
    (h : ∑ i, change B i z w < 1) : fibreLabel B z = fibreLabel B w := by
  have hh (j : ℕ) (hj : j ≤ m+1) : fibreLabel B z = fibreLabel B (splice j z w) := by
    induction j with
    | zero => exact congrArg (fibreLabel B) (by ext i; simp [splice])
    | succ j ih =>
      let i : Fin (m+1) := ⟨j,by omega⟩
      have hi := single_le_sum (s := univ) (fun l _ ↦ change_nonneg B l z w) (mem_univ i)
      exact (ih (by omega)).trans (label_across i z w (hi.trans_lt h))
  convert hh (m+1) le_rfl using 2
  ext i
  simp [splice,i.isLt]

/-- If every core fibre contains at most W selected points, there is a
residue whose positive excess satisfies the sharp outside-line estimate.
Here m+1 is the number of outside coordinates. -/
theorem line_stability {k m : ℕ} (B : Finset (Word (k+(m+1)))) {W : ℝ} (hW : 0 ≤ W)
    (width : ∀ z : Word (m+1),
      ∑ u, mark (· ∈ B) ((standard k (m+1)).equiv (u,z)) ≤ W) :
    ∃ r : Phase k, ((m:ℝ)+1) * (∑ x, max (excess B k r x) 0) ≤
      W * (3*((m:ℝ)+1)+4) * ∑ i, ∑ y, bad B i y := by
  classical
  let l := (m:ℝ)+1
  let b := ∑ i, ∑ y, bad B i y
  let cost (w : Word (m+1)) := ∑ i, ∑ z, change B i z w
  have total : ∑ w, cost w = (4:ℝ)^(m+1) * (3*b) := by
    unfold cost
    rw [sum_comm]
    simp only [sum_change,← mul_sum,b]
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le (s := (univ : Finset (Word (m+1))))
    (g := fun _ ↦ 3*b) univ_nonempty (by rw [total]; simp : ∑ w, cost w ≤ _)
  let miss (z : Word (m+1)) : ℝ := if ∃ r, Matches B z r then 0 else 1
  have miss_nn (z) : 0 ≤ miss z := by dsimp [miss]; split <;> norm_num
  have miss_i (i : Fin (m+1)) (z : Word (m+1)) : miss z ≤ bad B i (i.removeNth z) := by
    by_cases h : GoodLine B i (i.removeNth z)
    · obtain ⟨r,hr⟩ := h
      have hz : Matches B z r := by simpa using hr (z i)
      rw [show miss z = 0 from if_pos ⟨r,hz⟩]
      exact bad_nonneg ..
    · rw [bad,if_neg h]
      dsimp [miss]; split <;> norm_num
  have incomplete : l * (∑ z, miss z) ≤ 4*b := by
    have h (i : Fin (m+1)) : ∑ z, miss z ≤ 4 * ∑ y, bad B i y := by
      rw [← sum_remove]; exact sum_le_sum (fun z _ ↦ miss_i i z)
    simpa [l,b,← mul_sum] using sum_le_sum (s := univ) (fun i _ ↦ h i)
  let F := standard k (m+1)
  let r := fibreLabel B w
  have hp (z : Word (m+1)) : ∑ u, max (excess B k r (F.equiv (u,z))) 0 ≤
      W * (miss z + ∑ i, change B i z w) := by
    have nn := sum_nonneg (s := univ) fun i _ ↦ change_nonneg B i z w
    by_cases small : miss z + ∑ i, change B i z w < 1
    · have complete : ∃ t, Matches B z t := by
        by_contra hn
        rw [show miss z = 1 from if_neg hn] at small
        linarith
      obtain ⟨t,ht⟩ := complete
      have eqr : t = r := (fibreLabel_eq ht).symm.trans (labels_equal z w (by linarith [miss_nn z]))
      have hz (u : Word k) : excess B k r (F.equiv (u,z)) = 0 := by
        have hm := eqr ▸ ht u
        change (F.equiv (u,z) ∈ B ↔ phase k (F.equiv (u,z)) = r) at hm
        simp only [excess,mark,hm,sub_self]
      simp only [hz,max_self,sum_const_zero]
      exact mul_nonneg hW (add_nonneg (miss_nn z) nn)
    · have hpoint (u : Word k) : max (excess B k r (F.equiv (u,z))) 0 ≤ mark (· ∈ B) (F.equiv (u,z)) := by
        unfold excess mark; split_ifs <;> norm_num
      exact ((sum_le_sum (fun u _ ↦ hpoint u)).trans (width z)).trans
        (le_mul_of_one_le_right hW (le_of_not_gt small))
  refine ⟨r,?_⟩
  have bound : (∑ x, max (excess B k r x) 0) ≤ W * ((∑ z, miss z) + cost w) := by
    rw [F.sum_eq,sum_comm]
    calc
      _ ≤ _ := sum_le_sum (fun z _ ↦ hp z)
      _ = _ := by rw [← mul_sum,sum_add_distrib,sum_comm (f := fun z i ↦ change B i z w)]
  have hl : 0 ≤ l := by dsimp [l]; positivity
  change l * _ ≤ W*(3*l+4)*b
  calc
    _ ≤ l * (W * ((∑ z, miss z) + cost w)) := mul_le_mul_of_nonneg_left bound hl
    _ = W * (l*(∑ z, miss z) + l*cost w) := by ring
    _ ≤ W * (4*b + l*(3*b)) :=
      mul_le_mul_of_nonneg_left (add_le_add incomplete (mul_le_mul_of_nonneg_left hw hl)) hW
    _ = _ := by ring

end
end WeightedChains.DThree.FiveStability
