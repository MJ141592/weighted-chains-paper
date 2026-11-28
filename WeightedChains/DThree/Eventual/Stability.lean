import WeightedChains.DThree.Eventual.Rows

/-! Comparing the labels of two fibres by changing one coordinate at a time. -/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset

noncomputable section

def Matches {k l : ℕ} (B : Finset (Word (k+l))) (z : Word l) (r : Phase k) : Prop :=
  ∀ u : Word k, (standard k l).equiv (u,z) ∈ B ↔ phase k ((standard k l).equiv (u,z)) = r

private theorem matches_unique {k l : ℕ} {B : Finset (Word (k+l))} {z : Word l}
    {r t : Phase k} (hr : Matches B z r) (ht : Matches B z t) : r = t := by
  obtain ⟨T,hT,_⟩ := test_through (⊥ : Word k)
  obtain ⟨u,_,hu⟩ := hT.phase_exists (r-phase k z)
  have hp : phase k ((standard k l).equiv (u,z)) = r := by
    unfold phase at *
    rw [Blocks.rank_eq, Nat.cast_add, eq_sub_iff_add_eq.mp hu]
  exact hp.symm.trans ((ht u).mp ((hr u).mpr hp))

private def label {k l : ℕ} (B : Finset (Word (k+l))) (z : Word l) : Phase k := by
  classical
  exact if h : ∃ r, Matches B z r then h.choose else 0

private theorem label_eq {k l : ℕ} {B : Finset (Word (k+l))} {z : Word l}
    {r : Phase k} (hr : Matches B z r) : label B z = r := by
  classical
  rw [label, dif_pos (show ∃ t, Matches B z t from ⟨r,hr⟩)]
  exact matches_unique (Exists.choose_spec _) hr

def GoodLine {k m : ℕ} (B : Finset (Word (k+(m+1)))) (i : Fin (m+1)) (y : Word m) : Prop :=
  ∃ r, ∀ d : Digit, Matches B (i.insertNth d y) r

def bad {k m : ℕ} (B : Finset (Word (k+(m+1)))) (i : Fin (m+1)) (y : Word m) : ℝ := by
  classical
  exact if GoodLine B i y then 0 else 1

private def hybrid {l : ℕ} (j : ℕ) (z w : Word l) : Word l :=
  fun i ↦ if i.val < j then w i else z i

private theorem hybrid_remove {l : ℕ} (i : Fin (l+1)) (z w : Word (l+1)) :
    i.removeNth (hybrid (i.val+1) z w) = i.removeNth (hybrid i.val z w) := by
  funext j
  have hn : (i.succAbove j).val ≠ i.val := fun e ↦ Fin.succAbove_ne i j (Fin.ext e)
  simp only [Fin.removeNth_apply, hybrid, show (i.succAbove j).val < i.val + 1 ↔
    (i.succAbove j).val < i.val by omega]

private theorem good_at {k m : ℕ} {B : Finset (Word (k+(m+1)))} {i : Fin (m+1)}
    {z w : Word (m+1)} (h : GoodLine B i (i.removeNth z)) (hw : i.removeNth w = i.removeNth z) :
    Matches B z (label B w) := by
  obtain ⟨r,hr⟩ := h
  have h1 : Matches B z r := by simpa using hr (z i)
  have h2 : Matches B w r := by simpa only [← hw, Fin.insertNth_self_removeNth] using hr (w i)
  simpa only [label_eq h2] using h1

private theorem matches_of_path {k m : ℕ} {B : Finset (Word (k+(m+1)))} (z w : Word (m+1))
    (h : ∀ i : Fin (m+1), GoodLine B i (i.removeNth (hybrid i.val z w))) :
    Matches B z (label B w) := by
  have step (j : ℕ) (hj : j < m+1) : Matches B (hybrid j z w) (label B (hybrid (j+1) z w)) :=
    good_at (h ⟨j,hj⟩) (hybrid_remove ⟨j,hj⟩ z w)
  have start : hybrid 0 z w = z := by ext i; simp [hybrid]
  have finish : hybrid (m+1) z w = w := by ext i; simp [hybrid, i.isLt]
  have same (j : ℕ) (hj : j ≤ m+1) : label B z = label B (hybrid j z w) := by
    induction j with
    | zero => rw [start]
    | succ j ih => exact (ih (by omega)).trans (label_eq (step j (by omega)))
  have hz : Matches B z (label B z) := by
    have h0 := step 0 (by omega)
    rw [start] at h0
    exact label_eq h0 ▸ h0
  rwa [← finish, ← same _ le_rfl]

theorem eq_family_of_good_lines {k m : ℕ} {B : Finset (Word (k+(m+1)))}
    (h : ∀ i y, GoodLine B i y) : ∃ r, B = family _ k r := by
  let w : Word (m+1) := ⊥
  refine ⟨label B w, ?_⟩
  ext x
  obtain ⟨⟨u,z⟩,rfl⟩ := (standard k (m+1)).equiv.surjective x
  rw [mem_family]
  exact matches_of_path z w (fun i ↦ h i _) u

private def swapPrefix {l : ℕ} (j : ℕ) : Word l × Word l ≃ Word l × Word l where
  toFun p := (hybrid j p.1 p.2, hybrid j p.2 p.1)
  invFun p := (hybrid j p.1 p.2, hybrid j p.2 p.1)
  left_inv := by rintro ⟨z,w⟩; apply Prod.ext <;> funext i <;> by_cases h : i.val < j <;> simp [hybrid,h]
  right_inv := by rintro ⟨z,w⟩; apply Prod.ext <;> funext i <;> by_cases h : i.val < j <;> simp [hybrid,h]

private theorem sum_hybrid {l : ℕ} (G : Word l → ℝ) (j : ℕ) :
    ∑ w, ∑ z, G (hybrid j z w) = (4:ℝ)^l * ∑ z, G z := by
  have h := (swapPrefix (l := l) j).sum_comp (fun p ↦ G p.2)
  simpa [Fintype.sum_prod_type, swapPrefix] using h

private theorem sum_remove {m : ℕ} (G : Word m → ℝ) (i : Fin (m+1)) :
    ∑ z : Word (m+1), G (i.removeNth z) = 4 * ∑ y, G y := by
  let e := Fin.insertNthEquiv (fun _ ↦ Digit) i
  rw [← e.sum_comp (fun z ↦ G (i.removeNth z)), Fintype.sum_prod_type]
  change (∑ d : Digit, ∑ y : Word m, G (i.removeNth (i.insertNth (α := fun _ ↦ Digit) d y))) = _
  simp [Digit]

private theorem fibre_bound {k l : ℕ} (hk : 0 < k) {B : Finset (Word (k+l))}
    (hB : KSeparated (B : Set (Word (k+l))) k) (z : Word l) :
    ∑ u, mark (· ∈ B) ((standard k l).equiv (u,z)) ≤ (4:ℝ)^(k-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let F := standard (j+1) l
  let G (u : Word (j+1)) := mark (· ∈ B) (F.equiv (u,z))
  have hn (u) : 0 ≤ G u := by unfold G mark; split <;> norm_num
  have hline (u : Word j) : ∑ d, G (rowPoint u d) ≤ 1 := by
    obtain ⟨T,hT,ht⟩ := test_line u
    have hmass : ∑ x ∈ T, G x = (( (T.map (F.left z)).filter (· ∈ B)).card : ℝ) := by
      rw [← sum_mark]
      simp [G]
    refine (row_le_test G hn u ht).trans ?_
    rw [hmass]
    exact_mod_cast (F.left_test z hT).card_separated hB
  change ∑ u, G u ≤ _
  rw [sum_rows]
  simpa using sum_le_sum (s := univ) (fun u _ ↦ hline u)

/-- Some residue has total positive excess bounded by the number of bad lines. -/
theorem stability {k m : ℕ} (hk : 0 < k) (B : Finset (Word (k+(m+1))))
    (hB : KSeparated (B : Set (Word (k+(m+1)))) k) :
    ∃ r : Phase k, ∑ x, max (excess B k r x) 0 ≤
      (4:ℝ)^(k-1) * (4 * ∑ i, ∑ y, bad B i y) := by
  classical
  let G (i : Fin (m+1)) (z : Word (m+1)) := bad B i (i.removeNth z)
  let cost (w : Word (m+1)) := ∑ i : Fin (m+1), ∑ z, G i (hybrid i.val z w)
  have total : ∑ w, cost w = (4:ℝ)^(m+1) * (4 * ∑ i, ∑ y, bad B i y) := by
    unfold cost
    rw [sum_comm]
    calc
      _ = ∑ i : Fin (m+1), (4:ℝ)^(m+1) * ∑ z, G i z :=
        sum_congr rfl fun i _ ↦ sum_hybrid (G i) i.val
      _ = _ := by
        rw [← mul_sum]
        congr 1
        simp only [G, sum_remove, ← mul_sum]
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le (s := (univ : Finset (Word (m+1))))
    (g := fun _ ↦ 4 * ∑ i, ∑ y, bad B i y) univ_nonempty (by rw [total]; simp : ∑ w, cost w ≤ _)
  refine ⟨label B w, ?_⟩
  let F := standard k (m+1)
  have hp (z : Word (m+1)) :
      (∑ u, max (excess B k (label B w) (F.equiv (u,z))) 0) ≤
        (4:ℝ)^(k-1) * ∑ i : Fin (m+1), G i (hybrid i.val z w) := by
    have hgn (i : Fin (m+1)) : 0 ≤ G i (hybrid i.val z w) := by simp [G,bad]; split <;> norm_num
    by_cases h : ∀ i : Fin (m+1), GoodLine B i (i.removeNth (hybrid i.val z w))
    · have hz (u : Word k) : excess B k (label B w) (F.equiv (u,z)) = 0 := by
        have hm := matches_of_path z w h u
        change (F.equiv (u,z) ∈ B ↔ phase k (F.equiv (u,z)) = label B w) at hm
        simp only [excess, mark, hm, sub_self]
      simp only [hz, max_self, sum_const_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hgn i)
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have hsingle := single_le_sum (s := univ) (fun j _ ↦ hgn j) (mem_univ i)
      have hone : G i (hybrid i.val z w) = 1 := if_neg hi
      rw [hone] at hsingle
      have hpoint (u : Word k) : max (excess B k (label B w) (F.equiv (u,z))) 0 ≤
          mark (· ∈ B) (F.equiv (u,z)) := by unfold excess mark; split_ifs <;> norm_num
      exact ((sum_le_sum (fun u _ ↦ hpoint u)).trans (fibre_bound hk hB z)).trans
        (le_mul_of_one_le_right (by positivity) hsingle)
  rw [F.sum_eq, sum_comm]
  calc
    _ ≤ ∑ z : Word (m+1), (4:ℝ)^(k-1) * ∑ i : Fin (m+1), G i (hybrid i.val z w) :=
      sum_le_sum fun z _ ↦ hp z
    _ = (4:ℝ)^(k-1) * cost w := by rw [← mul_sum,sum_comm (s := (univ : Finset (Word (m+1))))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

end
end WeightedChains.DThree.Eventual
