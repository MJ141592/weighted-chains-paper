import WeightedChains.DThree.FiveStabilityBlocks
import WeightedChains.DThree.BlockThreshold

/-! From normalized path distributions to quantitative packings at sizes 30
and 99. The sixteen residue counts are checked by the cyclic digit recurrence. -/

namespace WeightedChains.DThree.FiveStability

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section

/-- A full-path distribution which is uniform on the words in each residue. -/
structure NormalizedPaths (k n : ℕ) where
  mass : Finset (Word n) → ℝ
  nonneg : ∀ T, 0 ≤ mass T
  unit : ∑ T, mass T = 1
  valid : ∀ T, 0 < mass T → Test k T
  uniform : ∀ x, (∑ T : Finset (Word n), if x ∈ T then mass T else 0) =
    1 / ((family n k (phase k x)).card : ℝ)

/-- Scale a normalized distribution by a common lower bound on residue size. -/
def NormalizedPaths.block {k n : ℕ} (D : NormalizedPaths k n) {L q : ℝ} (hL : 0 ≤ L)
    (bounds : ∀ r, L ≤ ((family n k r).card : ℝ) ∧
      (1-q)*((family n k r).card : ℝ) ≤ L) : FractionalBlock k n q := by
  let p (T : Finset (Word n)) := L * D.mass T
  apply PhaseBlocks.blockOfPaths p (fun T ↦ mul_nonneg hL (D.nonneg T))
    (fun T hp ↦ D.valid T ((mul_pos_iff_of_pos_left (lt_of_le_of_ne hL (by
      intro e; simp [p,← e] at hp))).mp hp))
  intro x
  have eq : (∑ T : Finset (Word n), if x ∈ T then p T else 0) =
      L / ((family n k (phase k x)).card : ℝ) := by
    calc
      _ = L * ∑ T : Finset (Word n), if x ∈ T then D.mass T else 0 := by
        rw [mul_sum]; simp [p,mul_ite]
      _ = _ := by rw [D.uniform]; ring
  have pos : (0:ℝ) < (family n k (phase k x)).card := by
    exact_mod_cast card_pos.mpr ⟨x,mem_family.mpr rfl⟩
  dsimp only
  rw [eq]
  exact ⟨(le_div_iff₀ pos).mpr (bounds _).2,(div_le_one pos).mpr (bounds _).1⟩

private def radix : ℕ := 2^199

/-- The rth digit of the cyclically reduced product polynomial. -/
private def population (n r : ℕ) : ℕ :=
  let polynomial := 1 + radix + radix^2 + radix^3
  polynomial^n % (radix^16-1) / radix^r % radix

private def recurrenceCheck : Bool :=
  (List.range 16).all (fun r ↦ population 0 r == (if r=0 then 1 else 0)) &&
  (List.range 99).all (fun n ↦ (List.range 16).all (fun r ↦
    population (n+1) r == population n r + population n ((r+15)%16) +
      population n ((r+14)%16) + population n ((r+13)%16)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem recurrence_checked : recurrenceCheck = true := by rfl

private theorem residue_card (n : ℕ) (hn : n ≤ 99) (r : Phase 5) :
    (family n 5 r).card = population n r.val := by
  have good := recurrence_checked
  unfold recurrenceCheck at good
  simp only [Bool.and_eq_true] at good
  induction n generalizing r with
  | zero =>
    have h := beq_iff_eq.mp (List.all_eq_true.mp good.1 r.val (List.mem_range.mpr (ZMod.val_lt r)))
    rw [h]
    by_cases e : r = 0
    · subst r; simp [family,phase,rank]
    · have er : r.val ≠ 0 := fun h ↦ e (by rw [← ZMod.natCast_zmod_val r,h]; rfl)
      simp [family,phase,rank,er,Ne.symm e]
  | succ n ih =>
    have row := List.all_eq_true.mp good.2 n (List.mem_range.mpr (by omega))
    have h := beq_iff_eq.mp (List.all_eq_true.mp row r.val (List.mem_range.mpr (ZMod.val_lt r)))
    have shift (d : ℕ) (hd : d ≤ 16) : (r-(d:Phase 5)).val = (r.val+(16-d))%16 := by
      have h : r-(d:Phase 5) = ((r.val+(16-d) : ℕ) : Phase 5) := by
        rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_sub hd]
        have hz : ((16:ℕ) : Phase 5) = 0 := ZMod.natCast_self 16
        rw [hz]; abel
      rw [h,ZMod.val_natCast]
    rw [card_family_step,ih (by omega),ih (by omega),ih (by omega),ih (by omega)]
    simpa only [Nat.cast_one,Nat.cast_ofNat] using
      (show population n r.val + population n (r-(1:ℕ):Phase 5).val +
          population n (r-(2:ℕ):Phase 5).val + population n (r-(3:ℕ):Phase 5).val = _ by
        rw [shift 1 (by omega),shift 2 (by omega),shift 3 (by omega)]
        exact h.symm)

private def boundsCheck (n anchor a b : ℕ) : Bool :=
  (List.range 16).all fun r ↦ Nat.ble (population n anchor) (population n r) &&
    Nat.ble (a * population n r) (b * population n anchor)

private theorem bounds_of_check {n anchor a b : ℕ} (hn : n ≤ 99) (hc : boundsCheck n anchor a b = true)
    (r : Phase 5) : population n anchor ≤ (family n 5 r).card ∧
      a * (family n 5 r).card ≤ b * population n anchor := by
  have h := List.all_eq_true.mp hc r.val (List.mem_range.mpr (ZMod.val_lt r))
  rw [residue_card n hn r]
  simpa only [Bool.and_eq_true,Nat.ble_eq] using h

/-- A normalized 30-coordinate distribution leaves at most 19/100 uncovered. -/
def block30 (D : NormalizedPaths 5 30) : FractionalBlock 5 30 (19/100 : ℝ) := by
  apply D.block (L := population 30 5) (Nat.cast_nonneg _)
  intro r
  obtain ⟨a,b⟩ := bounds_of_check (n := 30) (anchor := 5) (a := 81) (b := 100) (by omega) (by rfl) r
  refine ⟨by exact_mod_cast a,?_⟩
  have h : 81 * ((family 30 5 r).card : ℝ) ≤ 100*(population 30 5 : ℝ) := by exact_mod_cast b
  linarith

/-- A normalized 99-coordinate distribution leaves at most 1/4400 uncovered. -/
def block99 (D : NormalizedPaths 5 99) : FractionalBlock 5 99 (1/4400 : ℝ) := by
  apply D.block (L := population 99 12) (Nat.cast_nonneg _)
  intro r
  obtain ⟨a,b⟩ := bounds_of_check (n := 99) (anchor := 12) (a := 4399) (b := 4400) (by omega) (by rfl) r
  refine ⟨by exact_mod_cast a,?_⟩
  have h : 4399 * ((family 99 5 r).card : ℝ) ≤ 4400*(population 99 12 : ℝ) := by exact_mod_cast b
  linarith

/-- The tail criterion in terms of the normalized path distributions themselves. -/
theorem five_tail_of_normalized (C : NormalizedPaths 5 99) (D : NormalizedPaths 5 30)
    (R : BoxRecognition 5 (1/186 : ℝ)) {n : ℕ} (hn : 204 ≤ n) (B : Finset (Word n))
    (hB : KSeparated (B : Set (Word n)) 5) :
    B.card ≤ (lowerResidueFinset n 3 5).card ∧
      (B.card = (lowerResidueFinset n 3 5).card ↔
        B = lowerResidueFinset n 3 5 ∨ B = upperResidueFinset n 3 5) :=
  five_tail_of_box (block99 C) (block30 D) R hn B hB

end
end WeightedChains.DThree.FiveStability
