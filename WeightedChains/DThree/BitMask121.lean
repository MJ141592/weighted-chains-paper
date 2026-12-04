import WeightedChains.DThree.BitMaskChains
import WeightedChains.DThree.BitGrid121

/-!
# The first open square with either bit mask labelled

At dimension 121 and separation 11 a family can use the full high-bit
support and the low-bit count, or the full low-bit support and the high-bit
count. In both classes exactly the two central ordinary rank residues are
largest.
-/

namespace WeightedChains.DThree.BitMask121

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.BitCountConflict
  WeightedChains.DThree.BitGrid WeightedChains.DThree.BitMask
open WeightedChains.DThree.BitGridReplay (card_central card_upper colour)
open WeightedChains.DThree.Diagonal (Perm)
open Finset

attribute [local irreducible] grid residue words family chainGrid

/-- With the chosen mask empty, each coordinate chain sees this same cell
of the upper central residue. -/
private def anchor : Side → Cell
  | .high => (0, 12)
  | .low => (6, 0)

private theorem anchor_facts (s : Side) :
    s.count (anchor s) = 0 ∧ anchor s ∉ residue 11 ∧ anchor s ∈ residue 12 := by
  cases s <;> norm_num [anchor, Side.count, mem_residue, InGrid, colour]

/-- Both central residues are admissible for either labelled-mask class.
The same holds for every ordinary rank residue. -/
theorem residue_admissible (s : Side) (r : Phase 11) :
    BitMask.Determined s (family 121 11 r) ∧ KSeparated (family 121 11 r : Set (Word 121)) 11 := by
  obtain ⟨counts, sep⟩ := BitGrid121.residue_admissible r
  exact ⟨of_counts s counts, sep⟩

/-- Full labels for either bit may be retained while the other bit is
counted. The two central residues are the only maximum families. -/
theorem cardinality_and_uniqueness (s : Side) (B : Finset (Word 121)) (hB : BitMask.Determined s B)
    (sep : KSeparated (B : Set (Word 121)) 11) :
    B.card ≤ 238767056665345394266504982179075668876840298130153790797380072906500855 ∧
    (B.card = 238767056665345394266504982179075668876840298130153790797380072906500855 ↔
      B = family 121 11 11 ∨ B = family 121 11 12) := by
  obtain ⟨bound, tight⟩ := transfer_maximum s hB sep (fun S g ind ↦ (BitGrid121.grid_maximum S g ind).1)
  refine ⟨bound, ?_, ?_⟩
  · intro eq
    have classify (e : Perm 121) : chainGrid B e = residue 11 ∨ chainGrid B e = residue 12 :=
      (BitGrid121.grid_maximum _ (chainGrid_subset B e) (chainGrid_independent s hB sep e)).2.mp
        (tight eq e)
    obtain ⟨zero, lower, upper⟩ := anchor_facts s
    have shared (e : Perm 121) := mem_chainGrid_of_zero s hB zero 1 e
    by_cases ha : anchor s ∈ chainGrid B 1
    · right
      have constant (e : Perm 121) : chainGrid B e = residue 12 := by
        rcases classify e with h | h
        · exact (lower (h ▸ (shared e).mp ha)).elim
        · exact h
      exact (eq_words_of_constant_chainGrid s hB constant).trans (words_residue (by norm_num))
    · left
      have constant (e : Perm 121) : chainGrid B e = residue 11 := by
        rcases classify e with h | h
        · exact h
        · exact (ha ((shared e).mpr (h ▸ upper))).elim
      exact (eq_words_of_constant_chainGrid s hB constant).trans (words_residue (by norm_num))
  · rintro (rfl | rfl)
    · exact card_central
    · exact card_upper.trans card_central

end WeightedChains.DThree.BitMask121
