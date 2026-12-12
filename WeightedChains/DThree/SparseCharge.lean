import WeightedChains.DThree.Eventual.Tests

/-! Charging outsiders with few endpoint digits to missing words of a rank residue. -/

namespace WeightedChains.DThree.SparseCharge

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

variable {n k : ℕ}

/-- An outsider can reach the phase in at most `k` downward unit steps and has
few zeros, or it can reach the phase in at most `k` upward unit steps and has
few threes. -/
def Bad (r : Phase k) (x : Word n) : Prop :=
  ((phase k x - r).val ≤ k ∧ 10000 * typeOf x 0 ≤ n) ∨
  ((r - phase k x).val ≤ k ∧ 10000 * typeOf x 3 ≤ n)

instance (r : Phase k) (x : Word n) : Decidable (Bad r x) := by
  unfold Bad
  infer_instance

/-- The least factor in the numerator bounds every factor in the denominator. -/
private theorem choose_ratio (a b d : ℕ) (h : 16 * b ≤ a + 1 - d) :
    16 ^ d * b.choose d ≤ a.choose d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos d)
  calc
    d.factorial * (16 ^ d * b.choose d) = 16 ^ d * b.descFactorial d := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ 16 ^ d * b ^ d := Nat.mul_le_mul_left _ (b.descFactorial_le_pow d)
    _ = (16 * b) ^ d := (mul_pow ..).symm
    _ ≤ (a + 1 - d) ^ d := Nat.pow_le_pow_left h _
    _ ≤ a.descFactorial d := a.pow_sub_le_descFactorial d
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _

private theorem steep {d : ℕ} (x : Word n) (hd : 0 < d) (dim : 10000 * d ≤ n)
    (small : 10000 * typeOf x 0 ≤ n) :
    ∃ i : Fin 3, 16 * (typeOf x i.castSucc + d) ≤ typeOf x i.succ + 1 - d := by
  by_contra! h
  have a := h 0
  have b := h 1
  have c := h 2
  change typeOf x 1 + 1 - d < 16 * (typeOf x 0 + d) at a
  change typeOf x 2 + 1 - d < 16 * (typeOf x 1 + d) at b
  change typeOf x 3 + 1 - d < 16 * (typeOf x 2 + d) at c
  have total := sum_typeOf x
  rw [Fin.sum_univ_four] at total
  omega

private theorem steep_up {d : ℕ} (x : Word n) (hd : 0 < d) (dim : 10000 * d ≤ n)
    (small : 10000 * typeOf x 3 ≤ n) :
    ∃ i : Fin 3, 16 * (typeOf x i.succ + d) ≤ typeOf x i.castSucc + 1 - d := by
  by_contra! h
  have a := h 2
  have b := h 1
  have c := h 0
  change typeOf x 2 + 1 - d < 16 * (typeOf x 3 + d) at a
  change typeOf x 1 + 1 - d < 16 * (typeOf x 2 + d) at b
  change typeOf x 0 + 1 - d < 16 * (typeOf x 1 + d) at c
  have total := sum_typeOf x
  rw [Fin.sum_univ_four] at total
  omega

private def positions (x : Word n) (a : Digit) : Finset (Fin n) :=
  univ.filter fun i ↦ x i = a

private def paint (x : Word n) (b : Digit) (D : Finset (Fin n)) : Word n :=
  fun i ↦ if i ∈ D then b else x i

private def edits (a b : Digit) (d : ℕ) (x : Word n) : Finset (Word n) :=
  ((positions x a).powersetCard d).image (paint x b)

private theorem support_paint {x : Word n} {a b : Digit} (ne : a ≠ b)
    {D : Finset (Fin n)} (sub : D ⊆ positions x a) :
    differingCoordinates x (paint x b D) = D := by
  ext i
  by_cases hi : i ∈ D
  · simp [differingCoordinates, paint, hi, (mem_filter.mp (sub hi)).2, ne]
  · simp [differingCoordinates, paint, hi]

private theorem edit_card (x : Word n) {a b : Digit} (ne : a ≠ b) (d : ℕ) :
    (edits a b d x).card = (typeOf x a).choose d := by
  rw [edits, card_image_of_injOn, card_powersetCard]
  · rfl
  intro I hi J hj e
  calc
    I = differingCoordinates x (paint x b I) := (support_paint ne (mem_powersetCard.mp hi).1).symm
    _ = differingCoordinates x (paint x b J) := congrArg _ e
    _ = J := support_paint ne (mem_powersetCard.mp hj).1

private theorem reverse_edit {x y : Word n} {a b : Digit} {d : ℕ} (edge : y ∈ edits a b d x) :
    x ∈ edits b a d y := by
  obtain ⟨D, hd, rfl⟩ := mem_image.mp edge
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hd
  refine mem_image.mpr ⟨D, mem_powersetCard.mpr ⟨?_, size⟩, ?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by simp [paint, hi]⟩
  · funext i
    by_cases hi : i ∈ D
    · simp [paint, hi, (mem_filter.mp (sub hi)).2]
    · simp [paint, hi]

private theorem edit_count {x y : Word n} {a b : Digit} {d : ℕ} (ne : a ≠ b)
    (edge : y ∈ edits a b d x) : typeOf y b = typeOf x b + d := by
  obtain ⟨D, hd, rfl⟩ := mem_image.mp edge
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hd
  have disj : Disjoint (positions x b) D := by
    refine disjoint_left.mpr fun i hi hD ↦ ne ?_
    exact (mem_filter.mp (sub hD)).2.symm.trans (mem_filter.mp hi).2
  have eq : positions (paint x b D) b = positions x b ∪ D := by
    ext i
    by_cases hi : i ∈ D <;> simp [positions, paint, hi]
  change (positions _ _).card = (positions _ _).card + d
  rw [eq, card_union_of_disjoint disj, size]

private theorem edit_distance {x y : Word n} {a b : Digit} (ne : a ≠ b) {d : ℕ}
    (edge : y ∈ edits a b d x) : hammingDistance x y = d := by
  obtain ⟨D, hd, rfl⟩ := mem_image.mp edge
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hd
  rw [hammingDistance, support_paint ne sub, size]

private theorem edit_rise {x y : Word n} {a b : Digit} {d : ℕ} (adj : a.val + 1 = b.val)
    (edge : y ∈ edits a b d x) : x ≤ y ∧ rank x + d = rank y := by
  obtain ⟨D, hd, rfl⟩ := mem_image.mp edge
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hd
  constructor
  · intro i
    by_cases hi : i ∈ D
    · rw [paint, if_pos hi, (mem_filter.mp (sub hi)).2]
      exact Fin.le_def.mpr (by omega)
    · simp [paint, hi]
  · have digit (i : Fin n) : (paint x b D i).val = (x i).val + if i ∈ D then 1 else 0 := by
      by_cases hi : i ∈ D
      · simp [paint, hi, (mem_filter.mp (sub hi)).2, adj]
      · simp [paint, hi]
    simp [rank, digit, sum_add_distrib, size]

/-- Sources whose edits have sufficient expansion and all land in the target. -/
private def sources (X H : Finset (Word n)) (a b : Digit) (d : ℕ) : Finset (Word n) :=
  X.filter fun x ↦
    16 * (typeOf x b + d) ≤ typeOf x a + 1 - d ∧ edits a b d x ⊆ H

private theorem sources_bound (X H : Finset (Word n)) {a b : Digit} (ne : a ≠ b) (d : ℕ) :
    ((sources X H a b d).card : ℚ) ≤ (H.card : ℚ) * (1 / 16 : ℚ) ^ d := by
  classical
  let S := sources X H a b d
  let R (x y : Word n) := y ∈ edits a b d x
  let w (y : Word n) : ℚ := ((typeOf y b).choose d : ℚ)⁻¹
  have above (x : Word n) (hx : x ∈ S) : H.bipartiteAbove R x = edits a b d x := by
    ext y
    exact ⟨fun h ↦ ((mem_bipartiteAbove _).mp h).2,
      fun h ↦ (mem_bipartiteAbove _).mpr ⟨(mem_filter.mp hx).2.2 h, h⟩⟩
  have row (x : Word n) (hx : x ∈ S) : (16 : ℚ)^d ≤ ∑ y ∈ H.bipartiteAbove R x, w y := by
    rw [above x hx]
    have deg : 0 < (((typeOf x b + d).choose d : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left ..)
    calc
      (16 : ℚ)^d ≤ ((typeOf x a).choose d : ℚ) / ((typeOf x b + d).choose d : ℚ) := by
        apply (le_div_iff₀ deg).mpr
        exact_mod_cast choose_ratio _ _ _ (mem_filter.mp hx).2.1
      _ = ∑ _y ∈ edits a b d x, (((typeOf x b + d).choose d : ℚ))⁻¹ := by
        simp [edit_card x ne, div_eq_mul_inv]
      _ = _ := sum_congr rfl fun y hy ↦ by simp only [w, edit_count ne hy]
  have col (y : Word n) : (∑ _x ∈ S.bipartiteBelow R y, w y) ≤ 1 := by
    have sub : S.bipartiteBelow R y ⊆ edits b a d y := by
      intro x hx
      exact reverse_edit ((mem_bipartiteBelow _).mp hx).2
    have le := (card_le_card sub).trans_eq (edit_card y ne.symm d)
    rw [sum_const, nsmul_eq_mul]
    by_cases pos : 0 < (typeOf y b).choose d
    · unfold w
      rw [mul_inv_le_iff₀ (by exact_mod_cast pos), one_mul]
      exact_mod_cast le
    · simp [w, Nat.eq_zero_of_not_pos pos]
  have bound : (S.card : ℚ) * (16 : ℚ)^d ≤ (H.card : ℚ) := calc
    (S.card : ℚ) * (16 : ℚ)^d = ∑ _x ∈ S, (16 : ℚ)^d := by simp
    _ ≤ ∑ x ∈ S, ∑ y ∈ H.bipartiteAbove R x, w y := sum_le_sum row
    _ = ∑ y ∈ H, ∑ _x ∈ S.bipartiteBelow R y, w y :=
      sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow R _
    _ ≤ ∑ _y ∈ H, (1 : ℚ) := sum_le_sum fun y _ ↦ col y
    _ = _ := by simp
  simpa only [one_div, inv_pow, ← div_eq_mul_inv] using
    (le_div_iff₀ (by positivity : (0 : ℚ) < 16 ^ d)).mpr bound

private theorem adjacent_ne (i : Fin 3) : i.succ ≠ i.castSucc := by
  intro h
  have e := congrArg Fin.val h
  change i.val + 1 = i.val at e
  omega

private theorem down_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) (i : Fin 3) {x : Word n} (inside : x ∈ B) (outside : x ∉ family n k r)
    {d : ℕ} (gap : (phase k x - r).val = d) (short : d ≤ k) :
    edits i.succ i.castSucc d x ⊆ family n k r \ B := by
  intro y edge
  have adj : i.castSucc.val + 1 = i.succ.val := rfl
  obtain ⟨le, hr⟩ := edit_rise adj (reverse_edit edge)
  have he : phase k y + (d : Phase k) = phase k x := by
    simpa only [phase, ← Nat.cast_add] using congrArg (fun t : ℕ ↦ (t : Phase k)) hr
  have cast : (d : Phase k) = phase k x - r := by rw [← gap, ZMod.natCast_zmod_val]
  have hit : y ∈ family n k r := mem_family.mpr (by rw [cast] at he; linear_combination he)
  refine mem_sdiff.mpr ⟨hit, fun hy ↦ ?_⟩
  have ne : y ≠ x := fun h ↦ outside (h ▸ hit)
  have dist := edit_distance (adjacent_ne i) edge
  rw [hammingDistance_comm] at dist
  exact short.not_gt (dist ▸ sep hy inside le ne)

private theorem up_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) (i : Fin 3) {x : Word n} (inside : x ∈ B) (outside : x ∉ family n k r)
    {d : ℕ} (gap : (r - phase k x).val = d) (short : d ≤ k) :
    edits i.castSucc i.succ d x ⊆ family n k r \ B := by
  intro y edge
  have adj : i.castSucc.val + 1 = i.succ.val := rfl
  obtain ⟨le, hr⟩ := edit_rise adj edge
  have he : phase k x + (d : Phase k) = phase k y := by
    simpa only [phase, ← Nat.cast_add] using congrArg (fun t : ℕ ↦ (t : Phase k)) hr
  have cast : (d : Phase k) = r - phase k x := by rw [← gap, ZMod.natCast_zmod_val]
  have hit : y ∈ family n k r := mem_family.mpr (by rw [cast] at he; linear_combination -he)
  refine mem_sdiff.mpr ⟨hit, fun hy ↦ ?_⟩
  have ne : x ≠ y := fun h ↦ outside (h ▸ hit)
  have dist := edit_distance (adjacent_ne i).symm edge
  exact short.not_gt (dist ▸ sep inside hy le ne)

private def shell (X H : Finset (Word n)) (d : ℕ) : Finset (Word n) :=
  univ.biUnion fun i : Fin 3 ↦ sources X H i.succ i.castSucc d ∪ sources X H i.castSucc i.succ d

private theorem shell_bound (X H : Finset (Word n)) (d : ℕ) :
    ((shell X H d).card : ℚ) ≤ 6 * H.card * (1 / 16 : ℚ) ^ d := by
  let down (i : Fin 3) := sources X H i.succ i.castSucc d
  let up (i : Fin 3) := sources X H i.castSucc i.succ d
  have card : (shell X H d).card ≤ ∑ i, ((down i).card + (up i).card) := by
    exact card_biUnion_le.trans (sum_le_sum fun i _ ↦ card_union_le (down i) (up i))
  calc
    ((shell X H d).card : ℚ) ≤ ∑ i, (((down i).card : ℚ) + (up i).card) := by exact_mod_cast card
    _ ≤ ∑ _i : Fin 3, ((H.card : ℚ) * (1 / 16 : ℚ)^d + H.card * (1 / 16 : ℚ)^d) := by
      apply sum_le_sum
      intro i _
      exact add_le_add (sources_bound X H (adjacent_ne i) d) (sources_bound X H (adjacent_ne i).symm d)
    _ = _ := by simp; ring

private theorem geometric (k : ℕ) :
    (∑ j ∈ range k, (1 / 16 : ℚ) ^ (j+1)) ≤ 1 / 15 := by
  have ident : 15 * (∑ j ∈ range k, (1 / 16 : ℚ) ^ (j+1)) + (1 / 16 : ℚ)^k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ, mul_add]
      linarith
  have pos : 0 ≤ (1 / 16 : ℚ)^k := by positivity
  linarith

/-- A single adjacent digit ratio suffices, in the direction of the
prescribed phase. No assumption on the endpoint counts is needed. -/
def Steep (r : Phase k) (x : Word n) : Prop :=
  let d := (phase k x - r).val
  let e := (r - phase k x).val
  (d ≤ k ∧ ∃ i : Fin 3, 16 * (typeOf x i.castSucc + d) ≤ typeOf x i.succ + 1 - d) ∨
  (e ≤ k ∧ ∃ i : Fin 3, 16 * (typeOf x i.succ + e) ≤ typeOf x i.castSucc + 1 - e)

theorem steep_bound (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) (X : Finset (Word n)) (sub : X ⊆ B \ family n k r)
    (condition : ∀ x ∈ X, Steep r x) :
    5 * X.card ≤ 2 * (family n k r \ B).card := by
  classical
  let H := family n k r \ B
  have covered : X ⊆ (range k).biUnion (fun j ↦ shell X H (j+1)) := by
    intro x hx
    obtain ⟨inside, outside⟩ := mem_sdiff.mp (sub hx)
    have diff : phase k x ≠ r := fun e ↦ outside (mem_family.mpr e)
    rcases condition x hx with ⟨short,i,steepAt⟩ | ⟨short,i,steepAt⟩
    · let d := (phase k x - r).val
      have pos : 0 < d := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (sub_ne_zero.mpr diff))
      have hx' : x ∈ sources X H i.succ i.castSucc d :=
        mem_filter.mpr ⟨hx, steepAt, down_holes B sep r i inside outside rfl short⟩
      have eq : d - 1 + 1 = d := by omega
      exact mem_biUnion.mpr ⟨d-1, mem_range.mpr (by change d ≤ k at short; omega), by
        rw [eq]; exact mem_biUnion.mpr ⟨i, mem_univ _, mem_union_left _ hx'⟩⟩
    · let d := (r - phase k x).val
      have pos : 0 < d := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (sub_ne_zero.mpr diff.symm))
      have hx' : x ∈ sources X H i.castSucc i.succ d :=
        mem_filter.mpr ⟨hx, steepAt, up_holes B sep r i inside outside rfl short⟩
      have eq : d - 1 + 1 = d := by omega
      exact mem_biUnion.mpr ⟨d-1, mem_range.mpr (by change d ≤ k at short; omega), by
        rw [eq]; exact mem_biUnion.mpr ⟨i, mem_univ _, mem_union_right _ hx'⟩⟩
  have count := (card_le_card covered).trans card_biUnion_le
  have bound : (X.card : ℚ) ≤ 6 * H.card * (1 / 15 : ℚ) := calc
    (X.card : ℚ) ≤ ∑ j ∈ range k, ((shell X H (j+1)).card : ℚ) := by exact_mod_cast count
    _ ≤ ∑ j ∈ range k, 6 * H.card * (1 / 16 : ℚ) ^ (j+1) := sum_le_sum fun j _ ↦ shell_bound X H (j+1)
    _ = 6 * H.card * (∑ j ∈ range k, (1 / 16 : ℚ) ^ (j+1)) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (geometric k) (by positivity)
  have result : (5 : ℚ) * X.card ≤ 2 * H.card := by linarith
  exact_mod_cast result

/-- All sparse outsiders together account for at most two fifths of the
holes in the prescribed phase, uniformly in the separation parameter. -/
theorem bad_bound (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) (dim : 10000 * k ≤ n) :
    5 * ((B \ family n k r).filter (Bad r)).card ≤ 2 * (family n k r \ B).card := by
  apply steep_bound B sep r _ (filter_subset _ _)
  intro x hx
  obtain ⟨inX,hbad⟩ := mem_filter.mp hx
  have diff : phase k x ≠ r := fun e ↦ (mem_sdiff.mp inX).2 (mem_family.mpr e)
  rcases hbad with ⟨short,small⟩|⟨short,small⟩
  · have pos := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (sub_ne_zero.mpr diff))
    exact Or.inl ⟨short,steep x pos ((Nat.mul_le_mul_left 10000 short).trans dim) small⟩
  · have pos := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (sub_ne_zero.mpr diff.symm))
    exact Or.inr ⟨short,steep_up x pos ((Nat.mul_le_mul_left 10000 short).trans dim) small⟩

end WeightedChains.DThree.SparseCharge
