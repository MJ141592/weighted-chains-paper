import WeightedChains.DThree.FiveStabilityCore
import WeightedChains.DThree.Eventual.LocalRigidity

/-! Weighted recognition of a rank residue in a six-coordinate box. -/

namespace WeightedChains.DThree.FiveStability

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Diagonal Finset

noncomputable section

/-- The five-cube Lubell deficit on antichains other than its sixteen ranks. -/
def FiveLymGap : Prop :=
  ∀ S : Finset (Word 5), antichain S → (∀ j : Fin 16, S ≠ rankLayer 5 j.val) →
    (∑ x ∈ S, (1 : ℝ) / size 5 (rank x)) + 1 / 155 ≤ 1

private def fibre (S : Finset (Word 6)) (i : Fin 6) (t : Digit) : Finset (Word 5) :=
  univ.filter fun u ↦ i.insertNth (α := fun _ ↦ Digit) t u ∈ S

private def fullDirection (S : Finset (Word 6)) (i : Fin 6) : Prop :=
  ∀ t : Digit, ∃ r : Phase 5, ∀ x : Word 6, x i = t → (x ∈ S ↔ phase 5 x = r)

private theorem core_phase (u : Word 5) (r : Phase 5) :
    phase 5 u = r ↔ rank u = r.val := by
  have small : rank u < 16 := by have := rank_le u; omega
  have hr : r.val < 16 := ZMod.val_lt r
  change (rank u : ZMod 16) = r ↔ _
  rw [← ZMod.natCast_zmod_val r, ZMod.natCast_eq_natCast_iff]
  change rank u % 16 = r.val % 16 ↔ rank u = ((r.val : ZMod 16)).val
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt hr]

private theorem full_of_rank {S : Finset (Word 6)} {i : Fin 6} {t : Digit} {j : Fin 16}
    (h : fibre S i t = rankLayer 5 j.val) :
    ∃ r : Phase 5, ∀ x : Word 6, x i = t → (x ∈ S ↔ phase 5 x = r) := by
  let r : Phase 5 := j.val
  have rv : r.val = j.val := by
    change ((j.val : ZMod 16)).val = j.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  refine ⟨(t.val : Phase 5) + r, ?_⟩
  intro x hx
  let u := i.removeNth x
  have ins : i.insertNth (α := fun _ ↦ Digit) t u = x := by simp [u, ← hx]
  have hm : x ∈ S ↔ rank u = j.val := by
    have hf : u ∈ fibre S i t ↔ rank u = j.val := by rw [h,mem_rankLayer]
    simpa only [fibre,mem_filter,mem_univ,true_and,ins] using hf
  rw [hm, ← rv, ← core_phase, ← ins]
  simp only [phase, rank_insert, Nat.cast_add, add_right_inj]

private theorem fibre_antichain {S : Finset (Word 6)}
    (hS : KSeparated (S : Set (Word 6)) 5) (i : Fin 6) (t : Digit) :
    antichain (fibre S i t) := by
  intro x hx y hy le
  by_contra ne
  have unlike : i.insertNth (α := fun _ ↦ Digit) t x ≠ i.insertNth t y := by
    intro h
    exact ne (by simpa using congrArg i.removeNth h)
  have far := hS (mem_filter.mp hx).2 (mem_filter.mp hy).2 ((le_insert ..).mpr ⟨le_rfl,le⟩) unlike
  have near : hammingDistance x y ≤ 5 := by
    simpa [hammingDistance] using card_le_univ (differingCoordinates x y)
  exact far.not_ge (by simpa [dist_insert] using near)

/-- Two full directions suffice. A swap fixing the second carries the first
full direction to any prescribed third coordinate. -/
private theorem all_full_of_two {S : Finset (Word 6)} {i j : Fin 6} (ne : i ≠ j)
    (hi : fullDirection S i) (hj : fullDirection S j) : ∀ l, fullDirection S l := by
  intro l
  by_cases e : l = j
  · exact e ▸ hj
  intro t
  obtain ⟨r,hr⟩ := hi t
  refine ⟨r, fun x hx ↦ ?_⟩
  let p := Equiv.swap i l
  let y : Word 6 := x ∘ p
  have yi : y i = t := by simpa [y,p] using hx
  have yj : y j = x j := by simp [y,p,Equiv.swap_apply_of_ne_of_ne ne.symm (Ne.symm e)]
  have yr : phase 5 y = phase 5 x := by
    have rank_eq : rank y = rank x := Equiv.sum_comp p (fun a ↦ (x a).val)
    exact congrArg (fun n : ℕ ↦ (n : Phase 5)) rank_eq
  obtain ⟨s,hs⟩ := hj (x j)
  have same : x ∈ S ↔ y ∈ S := by rw [hs x rfl,hs y yj,yr]
  exact same.trans ((hr y yi).trans (by rw [yr]))

/-- A test in six coordinates has a fixed digit. Its least and greatest
words agree there, and every word of the test lies between them. -/
private theorem test_fixed {T : Finset (Word 6)} (hT : Test 5 T) :
    ∃ i : Fin 6, ∃ t : Digit, ∀ x ∈ T, x i = t := by
  have nonempty : T.Nonempty := card_pos.mp (by rw [hT.1]; norm_num)
  obtain ⟨a,ha,hmin⟩ := exists_min_image T rank nonempty
  obtain ⟨b,hb,hmax⟩ := exists_max_image T rank nonempty
  have low (x) (hx : x ∈ T) : a ≤ x := by
    obtain h | h := (hT.2 a ha x hx).1
    · exact h
    · by_contra hn
      exact (hmin x hx).not_gt (rank_strictMono h (fun e ↦ hn e.ge))
  have high (x) (hx : x ∈ T) : x ≤ b := by
    obtain h | h := (hT.2 x hx b hb).1
    · exact h
    · by_contra hn
      exact (hmax x hx).not_gt (rank_strictMono h (fun e ↦ hn e.ge))
  obtain ⟨i,hei⟩ : ∃ i, a i = b i := by
    by_contra! none
    have near := (hT.2 a ha b hb).2
    simp [hammingDistance,differingCoordinates,none] at near
  exact ⟨i,a i, fun x hx ↦ le_antisymm ((high x hx i).trans_eq hei.symm) (low x hx i)⟩

private theorem hits_of_full {S : Finset (Word 6)} (full : ∀ i, fullDirection S i) : Hits 5 S := by
  intro T hT
  obtain ⟨i,t,fixed⟩ := test_fixed hT
  obtain ⟨r,hr⟩ := full i t
  have eq : T.filter (· ∈ S) = T.filter (fun x ↦ phase 5 x = r) :=
    filter_congr (fun x hx ↦ hr x (fixed x hx))
  rw [eq]
  exact hT.card_family r

private def price (u : Word 5) : ℝ := 1 / size 5 (rank u)

private def mass (A : Finset (Word 5)) : ℝ := ∑ u ∈ A, price u

private def coverage (x : Word 6) : ℝ := (∑ i : Fin 6, price (i.removeNth x)) / 6

private theorem price_le_one (u : Word 5) : price u ≤ 1 := by
  have h : 1 ≤ (rankLayer 5 (rank u)).card := card_pos.mpr ⟨u,mem_rankLayer.mpr rfl⟩
  have one : 1 ≤ size 5 (rank u) := by rw [card_size]; exact_mod_cast h
  exact (div_le_iff₀ (size_pos_of_word u)).mpr (by simpa using one)

private theorem slice_sum (S : Finset (Word 6)) (i : Fin 6) :
    ∑ x ∈ S, price (i.removeNth x) = ∑ t : Digit, mass (fibre S i t) := by
  let e := Fin.insertNthEquiv (fun _ : Fin 6 ↦ Digit) i
  have pair (t : Digit) (u : Word 5) : e (t,u) = i.insertNth (α := fun _ ↦ Digit) t u := rfl
  calc
    _ = ∑ x, if x ∈ S then price (i.removeNth x) else 0 := by rw [← sum_filter]; simp
    _ = ∑ t : Digit, ∑ u : Word 5, if i.insertNth (α := fun _ ↦ Digit) t u ∈ S then price u else 0 := by
      rw [← e.sum_comp (fun x ↦ if x ∈ S then price (i.removeNth x) else 0), Fintype.sum_prod_type]
      simp only [pair,Fin.removeNth_insertNth]
    _ = _ := by simp only [mass,fibre,sum_filter]

private theorem coverage_sum (S : Finset (Word 6)) :
    ∑ x ∈ S, coverage x = (∑ i : Fin 6, ∑ t : Digit, mass (fibre S i t)) / 6 := by
  unfold coverage
  rw [← sum_div, sum_comm]
  simp_rw [slice_sum]

private theorem layer_mass (j : ℕ) (hj : j ≤ 15) : mass (rankLayer 5 j) = 1 := by
  unfold mass price
  have const (x : Word 5) (hx : x ∈ rankLayer 5 j) :
      (1 : ℝ) / size 5 (rank x) = 1 / size 5 j := by rw [mem_rankLayer.mp hx]
  rw [sum_congr rfl const, sum_const, nsmul_eq_mul, ← card_size, mul_one_div,
    div_self (size_pos (n := 5) hj).ne']

private theorem residue_mass (r : Phase 5) (i : Fin 6) (t : Digit) :
    mass (fibre (family 6 5 r) i t) = 1 := by
  let s : Phase 5 := r - (t.val : Phase 5)
  have eq : fibre (family 6 5 r) i t = rankLayer 5 s.val := by
    ext u
    simp only [fibre,mem_filter,mem_univ,true_and,mem_family,mem_rankLayer, ← core_phase]
    unfold phase
    rw [rank_insert, Nat.cast_add, add_comm, ← eq_sub_iff_add_eq]
  rw [eq]
  exact layer_mass _ (by have small : s.val < 16 := ZMod.val_lt s; omega)

private theorem direction_bound {S : Finset (Word 6)} (sep : KSeparated (S : Set (Word 6)) 5)
    (i : Fin 6) : (∑ t : Digit, mass (fibre S i t)) ≤ 4 := by
  have h := sum_le_sum (s := (univ : Finset Digit)) (fun t _ ↦ lym _ (fibre_antichain sep i t))
  simpa [Digit,mass,price] using h

private theorem direction_gap (gap : FiveLymGap) {S : Finset (Word 6)}
    (sep : KSeparated (S : Set (Word 6)) 5) (i : Fin 6) (bad : ¬ fullDirection S i) :
    (∑ t : Digit, mass (fibre S i t)) + 1 / 155 ≤ 4 := by
  obtain ⟨d,hd⟩ : ∃ d : Digit, ∀ j : Fin 16, fibre S i d ≠ rankLayer 5 j.val := by
    by_contra! all
    apply bad
    intro t
    obtain ⟨j,hj⟩ := all t
    exact full_of_rank hj
  have worse : mass (fibre S i d) + 1 / 155 ≤ 1 := gap _ (fibre_antichain sep i d) hd
  have rest := sum_le_sum (s := (univ.erase d)) (fun t _ ↦ lym _ (fibre_antichain sep i t))
  change (∑ t ∈ univ.erase d, mass (fibre S i t)) ≤ ∑ _t ∈ univ.erase d, (1 : ℝ) at rest
  simp [Digit] at rest
  linarith only [rest,worse]

/-- The averaged weights on the 24 five-dimensional fibres give a deficit
of at least 1/186 in every six-box whose trace is not a rank residue. -/
def sixBoxRecognition (gap : FiveLymGap) : BoxRecognition 5 (1 / 186) where
  weight := coverage
  nonneg x := by
    apply div_nonneg _ (by norm_num)
    exact sum_nonneg fun i _ ↦ (one_div_pos.mpr (size_pos_of_word (i.removeNth x))).le
  le_one x := by
    have h := sum_le_sum (s := (univ : Finset (Fin 6))) (fun i _ ↦ price_le_one (i.removeNth x))
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
    simpa [mul_comm] using h
  reference := 4
  residue r := by simp [coverage_sum,residue_mass,Digit]
  bound S sep := by
    rw [coverage_sum]
    have h := sum_le_sum (s := (univ : Finset (Fin 6))) (fun i _ ↦ direction_bound sep i)
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
    simpa [mul_comm] using h
  gap S sep bad := by
    classical
    obtain ⟨i,other⟩ : ∃ i : Fin 6, ∀ j, j ≠ i → ¬ fullDirection S j := by
      by_cases any : ∃ i, fullDirection S i
      · obtain ⟨i,hi⟩ := any
        refine ⟨i,fun j ne hj ↦ ?_⟩
        obtain ⟨r,hr⟩ := (hits_of_full (all_full_of_two ne hj hi)).eq_family (by norm_num)
        exact bad r hr
      · exact ⟨0, fun j _ hj ↦ any ⟨j,hj⟩⟩
    let M (j : Fin 6) := ∑ t : Digit, mass (fibre S j t)
    have hi : M i ≤ 4 := direction_bound sep i
    have rest := sum_le_sum (s := (univ.erase i)) (fun j hj ↦
      direction_gap gap sep j (other j (mem_erase.mp hj).1))
    change (∑ j ∈ univ.erase i, (M j + 1 / 155)) ≤ ∑ _j ∈ univ.erase i, (4 : ℝ) at rest
    rw [sum_add_distrib] at rest
    norm_num at rest
    rw [coverage_sum]
    change (∑ j, M j) / 6 + 1 / 186 ≤ 4
    linarith only [hi,rest]

end
end WeightedChains.DThree.FiveStability
