import WeightedChains.DThree.SquareElevenBudgetVerified
import WeightedChains.DThree.SquareElevenEdgeVerified
import WeightedChains.DThree.SquareElevenFaceReplay
import WeightedChains.DThree.SquareElevenIncidenceVerified
import WeightedChains.DThree.SquareElevenPricesVerified

/-! The extremal theorem for arbitrary labelled subsets of the 121-square. -/

namespace WeightedChains.DThree.SquareEleven

open WeightedChains.Cube Eventual FibreTypes Finset
open SquareElevenTables (Witness record edgeEntry)
open SquareElevenChecks (Index fullRow rowWeight validAt checkLinks)
open SquareElevenFace (common scale exterior price recip)
open SquareOrbitCover (integerPrice)

attribute [local irreducible] profiles family

/-- Coverage bounds the size of every separated family. Equality forces it to
meet every labelled central edge and hence to be one of the two residues. -/
theorem of_checked {W : Witness}
    (valid : ∀ i < 200035, validAt W i = true)
    (faces : ∀ a ≤ 121, SquareElevenFace.checked W.exterior.read W.extra.read a = true)
    (links : ∀ a ≤ 121, checkLinks W a = true)
    (edges : ∀ a ≤ 121, SquareElevenEdgeReplay.checked (record W) (edgeEntry W) a = true)
    (budget : common * (∑ t ∈ profiles 110, exterior W.exterior.read t) +
      ∑ i : Index, rowWeight W i = scale * (family 121 11 11).card)
    (B : Finset (Word 121)) (sep : KSeparated (B : Set (Word 121)) 11) :
    B.card ≤ (family 121 11 11).card ∧
      (B.card = (family 121 11 11).card ↔ B = family 121 11 11 ∨ B = family 121 11 12) := by
  let z := exterior W.exterior.read
  have scored := SquareElevenFace.scored_of_checked faces
  have inc (t : Counts) (ht : t ∈ profiles 121) :
      price z t + exterior W.extra.read t ≤ integerPrice 11 (fullRow W) (rowWeight W) z recip t :=
    Nat.add_le_add_left (SquareElevenChecks.extra_le valid links t ht) _
  obtain ⟨bound, equality⟩ := SquareOrbitCover.bound_and_saturation_integer
    (fullRow W) (rowWeight W) z recip 11 12 common scale (by omega : 11 ≤ 121)
    (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    SquareElevenFace.recip_normalized (SquareElevenChecks.realized valid)
    (fun t ht ↦ (scored.cover ht).trans (inc t ht))
    (fun t ht left right ↦ (scored.outside ht left right).trans_le (inc t ht))
    budget.le B sep
  refine ⟨bound, ?_, ?_⟩
  · intro eq
    have sat := equality eq
    apply eq_residue_of_hits_edges B sep
    · intro x hx
      exact mem_union.mpr ((sat.support x hx).imp mem_family.mpr mem_family.mpr)
    · intro x y edge
      obtain ⟨i, hi, pos, row⟩ := SquareElevenEdgeReplay.exists_row
        (record := record W) (edgeEntry := edgeEntry W) valid (fun a ha ↦ edges a (by omega)) edge
      let j : Index := ⟨i, hi⟩
      have positive : (0 : ℝ) < rowWeight W j := Nat.cast_pos.mpr pos
      have pair : fullRow W j = {typeOf x, typeOf y} := row
      rcases edge.2 with ⟨le, step⟩ | ⟨le, _, dist⟩
      · have dist := distance_le_rank_sub le
        exact sat.edge positive (Or.inl le) (by omega) pair
      · exact sat.edge positive (Or.inr le) ((hammingDistance_comm x y).symm ▸ dist) pair
  · rintro (rfl | rfl)
    · rfl
    · exact BitGridReplay.card_upper

/-- Each rank residue is separated, in particular both extremizers are admissible. -/
theorem residue_separated (r : Phase 11) : KSeparated (family 121 11 r : Set (Word 121)) 11 := by
  intro x y hx hy le ne
  exact lt_of_not_ge fun near ↦ ne (phase_inj_on_comparable le near
    ((mem_family.mp hx).trans (mem_family.mp hy).symm))

/-- The exact maximum at the eleventh square. The only extremizers are the
two central rank residues, even when membership depends on coordinate labels. -/
theorem cardinality_and_uniqueness (B : Finset (Word 121))
    (sep : KSeparated (B : Set (Word 121)) 11) :
    B.card ≤ 238767056665345394266504982179075668876840298130153790797380072906500855 ∧
      (B.card = 238767056665345394266504982179075668876840298130153790797380072906500855 ↔
        B = family 121 11 11 ∨ B = family 121 11 12) := by
  rw [← BitGridReplay.card_central]
  exact of_checked (W := SquareElevenTables.witness) SquareElevenIncidenceVerified.valid_all
    SquareElevenPricesVerified.checked_all SquareElevenIncidenceVerified.check_links_all
    (fun a ha ↦ SquareElevenEdgeVerified.checked_all a (by omega))
    SquareElevenBudgetVerified.cost B sep

end WeightedChains.DThree.SquareEleven
