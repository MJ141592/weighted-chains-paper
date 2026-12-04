import WeightedChains.DThree.BitGridTheory
import WeightedChains.DThree.BitGridReplay

/-!
# The first open square for families determined by both bit counts

At dimension 121 and separation 11 the two central ordinary rank residues
are the only largest separated unions of high- and low-bit count cells.
-/

namespace WeightedChains.DThree.BitGrid121

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.BitCountConflict
  WeightedChains.DThree.BitGrid WeightedChains.DThree.BitGridReplay Finset

attribute [local irreducible] grid residue words family

private theorem residue_weight {r : ℕ} (hr : r < 34) :
    (∑ p ∈ residue r, weight 121 p) = (family 121 11 (r : Phase 11)).card := by
  rw [← card_words (residue_subset r),words_residue hr]

/-- Exact weighted maximum and classification of the independent count grids. -/
theorem grid_maximum (S : Finset Cell) (hg : S ⊆ grid 121) (hi : Independent 11 S) :
    (∑ p ∈ S, weight 121 p) ≤
      238767056665345394266504982179075668876840298130153790797380072906500855 ∧
    ((∑ p ∈ S, weight 121 p) =
      238767056665345394266504982179075668876840298130153790797380072906500855 ↔
      S = residue 11 ∨ S = residue 12) := by
  obtain ⟨box,edge,hs,he,scored⟩ := exists_certificate
  obtain ⟨bound,classify⟩ := of_certificate local_width_normalized central_induction hs he scored hg hi
  have lower := (residue_weight (r := 11) (by norm_num)).trans card_central
  have upper := (residue_weight (r := 12) (by norm_num)).trans (card_upper.trans card_central)
  refine ⟨bound.trans_eq lower, fun eq ↦ classify (eq.trans lower.symm), ?_⟩
  rintro (rfl | rfl)
  · exact lower
  · exact upper

/-- Every ordinary rank residue is a separated family determined by the two counts. -/
theorem residue_admissible (r : Phase 11) : Determined (family 121 11 r) ∧
    KSeparated (family 121 11 r : Set (Word 121)) 11 := by
  constructor
  · intro x y he
    have eq : rank x = rank y := by rw [rank_eq x,rank_eq y,he]
    simp only [mem_family,phase,eq]
  · intro x y hx hy hxy ne
    by_contra! near
    have px := (mem_family (n := 121) (k := 11) (r := r) (x := x)).mp hx
    have py := (mem_family (n := 121) (k := 11) (r := r) (x := y)).mp hy
    exact ne (phase_inj_on_comparable hxy near (px.trans py.symm))

/-- The labelled extremal theorem for families whose membership depends only on
the total counts of high and low bits. Both central rank classes attain the bound. -/
theorem cardinality_and_uniqueness (B : Finset (Word 121)) (hB : Determined B)
    (sep : KSeparated (B : Set (Word 121)) 11) :
    B.card ≤ 238767056665345394266504982179075668876840298130153790797380072906500855 ∧
    (B.card = 238767056665345394266504982179075668876840298130153790797380072906500855 ↔
      B = family 121 11 11 ∨ B = family 121 11 12) := by
  let S := B.image bits
  have g : S ⊆ grid 121 := image_subset 121 B
  have w : words 121 S = B := words_image hB
  have hi : Independent 11 S := (independent_iff g).mpr (by rwa [w])
  have count : B.card = ∑ p ∈ S, weight 121 p := by rw [← w,card_words g]
  obtain ⟨bound,classify⟩ := grid_maximum S g hi
  refine ⟨count.trans_le bound, ?_, ?_⟩
  · intro eq
    rcases classify.mp (count.symm.trans eq) with lower | upper
    · exact Or.inl (w.symm.trans ((congrArg (words 121) lower).trans (words_residue (by norm_num))))
    · exact Or.inr (w.symm.trans ((congrArg (words 121) upper).trans (words_residue (by norm_num))))
  · rintro (rfl | rfl)
    · exact card_central
    · exact card_upper.trans card_central

end WeightedChains.DThree.BitGrid121
