import WeightedChains.DThree.BitGridReplayDefs
import WeightedChains.DThree.FibreConvolutionDefs

/-! The local widths and the exact central size follow from the four-term cyclic rank recurrence. -/
namespace WeightedChains.DThree.BitGridReplay

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

private def base : ℕ := 2^243

private def row (n r : ℕ) : ℕ :=
  let polynomial := 1+base+base^2+base^3
  let packed := polynomial^n % (base^34-1)
  packed / base^r % base

/-- The integer table is checked by recurrence, including all cyclic boundaries. -/
private def check : Bool :=
  (List.range 34).all (fun r ↦ row 0 r == (if r=0 then 1 else 0)) &&
  (List.range 121).all (fun n ↦ (List.range 34).all (fun r ↦
    row (n+1) r == row n r + row n ((r+33)%34) + row n ((r+32)%34) + row n ((r+31)%34)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem check_eq : check = true := by rfl

private theorem residue_card (n : ℕ) (hn : n ≤ 121) (r : Phase 11) :
    (family n 11 r).card = row n r.val := by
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
        (r-(d:Phase 11)).val = (r.val+(34-d))%34 := by
      have h : r-(d:Phase 11) = ((r.val+(34-d) : ℕ) : Phase 11) := by
        rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_sub (show d ≤ 34 by omega)]
        change r - (d : Phase 11) = r + ((34:ℕ) - (d:Phase 11))
        have zero : ((34:ℕ) : Phase 11) = 0 := ZMod.natCast_self 34
        rw [zero]; abel
      rw [h,ZMod.val_natCast]
    rw [card_family_step,ih (by omega),ih (by omega),ih (by omega),ih (by omega)]
    simpa only [Nat.cast_one,Nat.cast_ofNat] using
      (show row n r.val + row n (r-(1:ℕ):Phase 11).val +
          row n (r-(2:ℕ):Phase 11).val + row n (r-(3:ℕ):Phase 11).val = _ by
        rw [residue 1 (by omega) (by omega),residue 2 (by omega) (by omega),
          residue 3 (by omega) (by omega)]
        exact step.symm)

/-- The small table of active rank widths is the actual eleven-cube rank
profile, and its listed common denominator clears every width. -/
theorem local_width_normalized (r : ℕ) (hr : r ≤ 33) :
    ((common / width r : ℕ) : ℝ) *
      Diagonal.size 11 r = common := by
  have small : (List.range 34).all (fun j ↦
      (row 11 j == width j) &&
      ((common / width j) * row 11 j ==
        common)) = true := by rfl
  have checked := List.all_eq_true.mp small r (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,beq_iff_eq] at checked
  have same : family 11 11 (r : Phase 11) = rankLayer 11 r := by
    ext x
    rw [mem_family,mem_rankLayer]
    have cap := rank_le x
    change ((rank x : ℕ) : Phase 11) = (r : Phase 11) ↔ _
    rw [ZMod.natCast_eq_natCast_iff]
    change rank x % 34 = r % 34 ↔ _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have val : (r : Phase 11).val = r := by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have count := residue_card 11 (by omega) (r : Phase 11)
  rw [same,val] at count
  rw [Diagonal.card_size,count]
  exact_mod_cast checked.2

/-- Exact size of the central residue at separation eleven on the 121-square. -/
theorem card_central : (family 121 11 11).card =
    238767056665345394266504982179075668876840298130153790797380072906500855 := by
  rw [residue_card 121 (by omega)]
  rfl

/-- The adjacent central rank residue has the same size. -/
theorem card_upper : (family 121 11 12).card = (family 121 11 11).card := by
  rw [residue_card 121 (by omega), residue_card 121 (by omega)]
  rfl

end WeightedChains.DThree.BitGridReplay
