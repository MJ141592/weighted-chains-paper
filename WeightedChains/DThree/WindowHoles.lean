import WeightedChains.DThree.ResidueEdits

/-!
# Missing words in a coordinate window

Every choice of `k` free coordinates through an outsider contains a missing
word of the target phase. If each witness changes at least `h` coordinates,
double-counting shows that a window of at least `2 * k` coordinates contains
at least `2 ^ h` missing words. On coordinates where the outsider has an
extreme digit, the directed phase difference determines `h`.
-/

namespace WeightedChains.DThree.WindowHoles

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

variable {n k : ℕ}

private theorem choose_drop {t k h : ℕ} (wide : 2 * k ≤ t) (hk : h ≤ k) :
    2 ^ h * (t - h).choose (k - h) ≤ t.choose k := by
  induction h generalizing t k with
  | zero => simp
  | succ h ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have step : 2 * m.choose j ≤ (m + 1).choose (j + 1) := by
      apply (Nat.mul_le_mul_right_iff (Nat.succ_pos j)).mp
      rw [← Nat.add_one_mul_choose_eq]
      calc
        2 * m.choose j * (j + 1) = (2 * (j + 1)) * m.choose j := by ac_rfl
        _ ≤ (m + 1) * m.choose j := Nat.mul_le_mul_right _ wide
    have prev := ih (t := m) (k := j) (by omega) (by omega)
    simp only [Nat.succ_sub_succ_eq_sub, pow_succ']
    exact (Nat.mul_assoc .. ▸ Nat.mul_le_mul_left 2 prev).trans step

/-- Count witnesses in a window when every `k`-face contains a witness
whose support has at least `h` coordinates. -/
theorem face_hitting_power (H : Finset (Word n)) (x : Word n) (T : Finset (Fin n))
    {h : ℕ} (wide : 2 * k ≤ T.card) (hk : h ≤ k)
    (hit : ∀ S ∈ T.powersetCard k, ∃ y ∈ H,
      differingCoordinates x y ⊆ S ∧ h ≤ hammingDistance x y) :
    2 ^ h ≤ (H.filter fun y ↦ differingCoordinates x y ⊆ T).card := by
  classical
  let W := H.filter fun y ↦ differingCoordinates x y ⊆ T ∧ h ≤ hammingDistance x y
  let faces := T.powersetCard k
  let inc (S : Finset (Fin n)) (y : Word n) : ℕ :=
    if differingCoordinates x y ⊆ S then 1 else 0
  have rows (S) (hS : S ∈ faces) : 1 ≤ ∑ y ∈ W, inc S y := by
    obtain ⟨y, hy, supp, far⟩ := hit S hS
    have inW : y ∈ W := mem_filter.mpr
      ⟨hy, supp.trans (mem_powersetCard.mp hS).1, far⟩
    simpa only [inc, ← card_filter] using
      (one_le_card.mpr (show (W.filter fun z ↦ differingCoordinates x z ⊆ S).Nonempty from
        ⟨y, mem_filter.mpr ⟨inW, supp⟩⟩))
  have cols (y) (hy : y ∈ W) :
      (∑ S ∈ faces, inc S y) ≤ (T.card - h).choose (k - h) := by
    obtain ⟨D, sub, size⟩ := exists_subset_card_eq (mem_filter.mp hy).2.2
    have inT : D ⊆ T := sub.trans (mem_filter.mp hy).2.1
    have contain : faces.filter (differingCoordinates x y ⊆ ·) ⊆ faces.filter (D ⊆ ·) :=
      fun S hS ↦ mem_filter.mpr ⟨(mem_filter.mp hS).1, sub.trans (mem_filter.mp hS).2⟩
    simpa only [faces, inc, ← card_filter,
      card_filter_powersetCard_subset D T k inT (size ▸ hk), size] using card_le_card contain
  have lower := sum_le_sum rows
  rw [sum_comm] at lower
  have count : T.card.choose k ≤ W.card * (T.card - h).choose (k - h) := by
    simpa [faces] using lower.trans (sum_le_sum cols)
  have hW : 2 ^ h ≤ W.card :=
    (Nat.mul_le_mul_right_iff (Nat.choose_pos (show k - h ≤ T.card - h by omega))).mp
      ((choose_drop wide hk).trans count)
  exact hW.trans (card_le_card fun _ hy ↦
    mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1⟩)

/-- If comparable holes within distance `k` in the window change at least
`h` coordinates, the window contains at least `2 ^ h` holes. -/
theorem window_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r)
    (T : Finset (Fin n)) {h : ℕ} (wide : 2 * k ≤ T.card) (hk : h ≤ k)
    (far : ∀ y ∈ family n k r \ B, differingCoordinates x y ⊆ T →
      (x ≤ y ∨ y ≤ x) → hammingDistance x y ≤ k → h ≤ hammingDistance x y) :
    2 ^ h ≤ ((family n k r \ B).filter fun y ↦ differingCoordinates x y ⊆ T).card := by
  apply face_hitting_power _ _ _ wide hk
  intro S hS
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hS
  obtain ⟨y, hy, comp, supp⟩ := ResidueEdits.face_neighbour x r S size
  have ne : x ≠ y := fun e ↦ out (e ▸ hy)
  have short : hammingDistance x y ≤ k := (card_le_card supp).trans_eq size
  have hole : y ∈ family n k r \ B := mem_sdiff.mpr ⟨hy, by
    intro hyB
    rcases comp with hxy | hyx
    · exact short.not_gt (sep inside hyB hxy ne)
    · exact short.not_gt ((hammingDistance_comm y x) ▸ sep hyB inside hyx ne.symm)⟩
  exact ⟨y, hole, supp, far y hole (supp.trans sub) comp short⟩

/-- The circular rank distance forces an exponential number of holes in
every window containing at least `2 * k` coordinates. -/
theorem phase_window_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r)
    (T : Finset (Fin n)) (wide : 2 * k ≤ T.card) :
    2 ^ ((ResidueEdits.phaseGap x r + 2) / 3) ≤
      ((family n k r \ B).filter fun y ↦ differingCoordinates x y ⊆ T).card := by
  apply window_holes B sep r inside out T wide
  · have gap := min_le_left (r - phase k x).val (phase k x - r).val
    have val := ZMod.val_lt (r - phase k x)
    unfold ResidueEdits.phaseGap
    omega
  · intro y hy _ _ _
    have dist := ResidueEdits.phaseGap_le (k := k) x y
    rw [mem_family.mp (mem_sdiff.mp hy).1] at dist
    omega

private theorem directed_gap_le {x y : Word n} (hxy : x ≤ y) :
    (phase k y - phase k x).val ≤ 3 * hammingDistance x y := by
  rw [phase, phase, ← Nat.cast_sub (rank_mono hxy), ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans (by simpa only [Nat.mul_comm] using
    rank_sub_le_hammingDistance_mul x y hxy)

private theorem enlarge_window (H : Finset (Word n)) (x : Word n)
    {U T : Finset (Fin n)} (sub : U ⊆ T) :
    (H.filter fun y ↦ differingCoordinates x y ⊆ U).card ≤
      (H.filter fun y ↦ differingCoordinates x y ⊆ T).card :=
  card_le_card fun _ hy ↦ mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.trans sub⟩

/-- If the window contains at least `2 * k` zeros of the outsider, it
contains exponentially many holes at a cost set by the forward phase gap. -/
theorem zero_window_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r)
    (T : Finset (Fin n)) (wide : 2 * k ≤ (T.filter fun i ↦ x i = 0).card) :
    2 ^ (((r - phase k x).val + 2) / 3) ≤
      ((family n k r \ B).filter fun y ↦ differingCoordinates x y ⊆ T).card := by
  apply le_trans _ (enlarge_window _ x (filter_subset (fun i ↦ x i = 0) T))
  apply window_holes B sep r inside out _ wide
  · have val := ZMod.val_lt (r - phase k x)
    omega
  · intro y hy supp _ _
    have up : x ≤ y := by
      intro i
      by_cases he : x i = y i
      · exact he.le
      · have zero := (mem_filter.mp (supp (mem_filter.mpr ⟨mem_univ _, he⟩))).2
        simp [zero]
    have dist := directed_gap_le (k := k) up
    rw [mem_family.mp (mem_sdiff.mp hy).1] at dist
    omega

/-- If the window contains at least `2 * k` threes of the outsider, the
backward phase gap gives the corresponding exponential lower bound. -/
theorem three_window_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r)
    (T : Finset (Fin n)) (wide : 2 * k ≤ (T.filter fun i ↦ x i = 3).card) :
    2 ^ (((phase k x - r).val + 2) / 3) ≤
      ((family n k r \ B).filter fun y ↦ differingCoordinates x y ⊆ T).card := by
  apply le_trans _ (enlarge_window _ x (filter_subset (fun i ↦ x i = 3) T))
  apply window_holes B sep r inside out _ wide
  · have val := ZMod.val_lt (phase k x - r)
    omega
  · intro y hy supp _ _
    have down : y ≤ x := by
      intro i
      by_cases he : x i = y i
      · exact he.ge
      · have three := (mem_filter.mp (supp (mem_filter.mpr ⟨mem_univ _, he⟩))).2
        rw [three]
        exact Nat.le_of_lt_succ (y i).isLt
    have dist := directed_gap_le (k := k) down
    rw [mem_family.mp (mem_sdiff.mp hy).1, hammingDistance_comm y x] at dist
    omega

end WeightedChains.DThree.WindowHoles
