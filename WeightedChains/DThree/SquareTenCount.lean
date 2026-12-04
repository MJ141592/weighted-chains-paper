import WeightedChains.DThree.FibreConvolutionDefs

/-! Count the 100-dimensional central residue by its four-term digit recurrence. -/
namespace WeightedChains.DThree.SquareTen

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

private def base : ℕ := 2^201

private def row (n r : ℕ) : ℕ :=
  let polynomial := 1+base+base^2+base^3
  let packed := polynomial^n % (base^31-1)
  packed / base^r % base

/-- The integer table is checked by recurrence, including all cyclic boundaries. -/
private def check : Bool :=
  (List.range 31).all (fun r ↦ row 0 r == (if r=0 then 1 else 0)) &&
  (List.range 100).all (fun n ↦ (List.range 31).all (fun r ↦
    row (n+1) r == row n r + row n ((r+30)%31) + row n ((r+29)%31) + row n ((r+28)%31)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem check_eq : check = true := by rfl

private theorem residue_card (n : ℕ) (hn : n ≤ 100) (r : Phase 10) :
    (family n 10 r).card = row n r.val := by
  have good := check_eq
  unfold check at good
  simp only [Bool.and_eq_true] at good
  induction n generalizing r with
  | zero =>
    have val := List.all_eq_true.mp good.1 r.val (List.mem_range.mpr (ZMod.val_lt r))
    have val := beq_iff_eq.mp val
    rw [val]
    by_cases h : r = 0
    · subst r; simp [family,phase,rank]
    · have hv : r.val ≠ 0 := fun e ↦ h (by rw [← ZMod.natCast_zmod_val r,e]; rfl)
      simp [family,phase,rank,hv,Ne.symm h]
  | succ n ih =>
    have outer := List.all_eq_true.mp good.2 n (List.mem_range.mpr (by omega))
    have step := beq_iff_eq.mp (List.all_eq_true.mp outer r.val (List.mem_range.mpr (ZMod.val_lt r)))
    have residue (d : ℕ) (hd : 1 ≤ d) (cap : d ≤ 3) :
        (r-(d:Phase 10)).val = (r.val+(31-d))%31 := by
      have h : r-(d:Phase 10) = ((r.val+(31-d) : ℕ) : Phase 10) := by
        rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_sub (show d ≤ 31 by omega)]
        change r - (d : Phase 10) = r + ((31:ℕ) - (d:Phase 10))
        have zero : ((31:ℕ) : Phase 10) = 0 := ZMod.natCast_self 31
        rw [zero]; abel
      rw [h,ZMod.val_natCast]
    rw [card_family_step,ih (by omega),ih (by omega),ih (by omega),ih (by omega)]
    simpa only [Nat.cast_one,Nat.cast_ofNat] using
      (show row n r.val + row n (r-(1:ℕ):Phase 10).val +
          row n (r-(2:ℕ):Phase 10).val + row n (r-(3:ℕ):Phase 10).val = _ by
        rw [residue 1 (by omega) (by omega),residue 2 (by omega) (by omega),
          residue 3 (by omega) (by omega)]
        exact step.symm)

/-- The small table of active rank widths is the actual ten-cube rank
profile, and its listed common denominator clears every width. -/
theorem local_width_normalized (r : ℕ) (hr : r ≤ 30) :
    ((FibreConvolution.common / FibreConvolution.localWidth r : ℕ) : ℝ) *
      Diagonal.size 10 r = FibreConvolution.common := by
  have small : (List.range 31).all (fun j ↦
      (row 10 j == FibreConvolution.localWidth j) &&
      ((FibreConvolution.common / FibreConvolution.localWidth j) * row 10 j ==
        FibreConvolution.common)) = true := by rfl
  have checked := List.all_eq_true.mp small r (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,beq_iff_eq] at checked
  have same : family 10 10 (r : Phase 10) = rankLayer 10 r := by
    ext x
    rw [mem_family,mem_rankLayer]
    have cap := rank_le x
    change ((rank x : ℕ) : Phase 10) = (r : Phase 10) ↔ _
    rw [ZMod.natCast_eq_natCast_iff]
    change rank x % 31 = r % 31 ↔ _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have val : (r : Phase 10).val = r := by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have count := residue_card 10 (by omega) (r : Phase 10)
  rw [same,val] at count
  rw [Diagonal.card_size,count]
  exact_mod_cast checked.2

/-- Exact size of the central residue at separation ten on the 100-square. -/
theorem card_central : (family 100 10 26).card =
    59674581538814447048803727709832394526452423406637343269544 := by
  rw [residue_card 100 (by omega)]
  rfl

end WeightedChains.DThree.SquareTen
