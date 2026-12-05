import WeightedChains.DThree.Diagonal.OrbitAverage
import WeightedChains.DThree.FibreTypes

/-!
# Rounding a labelled family on two rank residues

Average the indicator of a separated family over coordinate permutations.
Each forbidden pair has total multiplicity at most the number of permutations.
Reading the two phases from opposite ends of this integer interval gives
separated unions of digit types whose average cardinality is the original one.
-/

namespace WeightedChains.DThree.TwoPhaseRounding

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
open WeightedChains.DThree.Diagonal (Perm rotate rotate_distance marks orbitSum
  orbitSum_same_type sum_orbit)

variable {n k : ℕ}

private theorem orbitSum_le (B : Finset (Word n)) (x : Word n) :
    orbitSum B x ≤ Fintype.card (Perm n) := by
  have each (p : Perm n) : marks B p x ≤ 1 := by
    unfold marks
    split <;> omega
  simpa [orbitSum] using sum_le_sum (s := univ) (fun p _ ↦ each p)

/-- A forbidden comparable pair contributes at most once per permutation. -/
theorem orbitSum_add_le {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    {x y : Word n} (le : x ≤ y) (ne : x ≠ y) (near : hammingDistance x y ≤ k) :
    orbitSum B x + orbitSum B y ≤ Fintype.card (Perm n) := by
  have each (p : Perm n) : marks B p x + marks B p y ≤ 1 := by
    by_cases hx : rotate p x ∈ B <;> by_cases hy : rotate p y ∈ B
    · have far := sep hx hy (fun i ↦ le (p i)) (fun h ↦ ne ((rotate p).injective h))
      rw [rotate_distance] at far
      exact (near.not_gt far).elim
    all_goals simp [marks, hx, hy]
  simpa [orbitSum, sum_add_distrib] using sum_le_sum (s := univ) (fun p _ ↦ each p)

/-- Select an initial interval of thresholds in phase `r` and a final interval
in phase `s`. If the phases coincide, the initial interval takes priority. -/
noncomputable def threshold (B : Finset (Word n)) (r s : Phase k) (j : ℕ) :
    Finset (Word n) := by
  classical
  exact univ.filter fun x ↦ if phase k x = r then j < orbitSum B x else
    phase k x = s ∧ Fintype.card (Perm n) - orbitSum B x ≤ j

private theorem mem_threshold {B : Finset (Word n)} {r s : Phase k} {j : ℕ} {x : Word n} :
    x ∈ threshold B r s j ↔ (phase k x = r ∧ j < orbitSum B x) ∨
      (phase k x = s ∧ phase k x ≠ r ∧ Fintype.card (Perm n) - orbitSum B x ≤ j) := by
  classical
  by_cases hr : phase k x = r <;> simp [threshold, hr]

theorem threshold_subset (B : Finset (Word n)) (r s : Phase k) (j : ℕ) :
    threshold B r s j ⊆ family n k r ∪ family n k s := by
  intro x hx
  exact mem_union.mpr ((mem_threshold.mp hx).imp
    (fun h ↦ mem_family.mpr h.1) (fun h ↦ mem_family.mpr h.1))

theorem threshold_same_type (B : Finset (Word n)) (r s : Phase k) (j : ℕ)
    {x y : Word n} (ht : typeOf x = typeOf y) :
    x ∈ threshold B r s j ↔ y ∈ threshold B r s j := by
  have hr : rank x = rank y := by
    rw [← FibreTypes.rank_type x, ← FibreTypes.rank_type y, ht]
  rw [mem_threshold, mem_threshold]
  simp only [phase, hr, orbitSum_same_type B (congrFun ht)]

/-- Every threshold is separated, including in a single phase. -/
theorem threshold_separated {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (r s : Phase k) (j : ℕ) : KSeparated (threshold B r s j : Set (Word n)) k := by
  intro x y hx hy le ne
  by_contra! near
  have diff : phase k x ≠ phase k y := fun eq ↦ ne (phase_inj_on_comparable le near eq)
  have bound := orbitSum_add_le sep le ne near
  rcases mem_threshold.mp hx with ⟨px, hx⟩ | ⟨px, _, hx⟩ <;>
    rcases mem_threshold.mp hy with ⟨py, hy⟩ | ⟨py, _, hy⟩
  · exact diff (px.trans py.symm)
  · omega
  · omega
  · exact diff (px.trans py.symm)

/-- Across all thresholds, a labelled word appears exactly as many times as
its coordinate permutations put it in the original family. -/
theorem threshold_count {B : Finset (Word n)} {r s : Phase k}
    (support : B ⊆ family n k r ∪ family n k s) (x : Word n) :
    ((range (Fintype.card (Perm n))).filter (fun j ↦ x ∈ threshold B r s j)).card = orbitSum B x := by
  classical
  let D := Fintype.card (Perm n)
  have bound : orbitSum B x ≤ D := orbitSum_le B x
  by_cases hr : phase k x = r
  · have eq : (range D).filter (fun j ↦ x ∈ threshold B r s j) = range (orbitSum B x) := by
      ext j
      simp only [mem_filter, mem_range, threshold, mem_univ, true_and, if_pos hr]
      omega
    rw [eq, card_range]
  by_cases hs : phase k x = s
  · have hsr : s ≠ r := fun e ↦ hr (hs.trans e)
    have eq : (range D).filter (fun j ↦ x ∈ threshold B r s j) = Ico (D - orbitSum B x) D := by
      ext j
      simp [threshold, hs, hsr, D, and_comm]
    rw [eq, Nat.card_Ico]
    omega
  · have outside (p : Perm n) : rotate p x ∉ B := by
      intro hx
      have rank_eq : rank (rotate p x) = rank x := Equiv.sum_comp p (fun i ↦ (x i).val)
      have h := support hx
      simp only [mem_union, mem_family, phase, rank_eq] at h
      exact h.elim hr hs
    simp [mem_threshold, hr, hs, orbitSum, marks, outside]

/-- The sum of cardinalities over the permutation-sized threshold interval. -/
theorem sum_threshold_card {B : Finset (Word n)} {r s : Phase k}
    (support : B ⊆ family n k r ∪ family n k s) :
    ∑ j ∈ range (Fintype.card (Perm n)), (threshold B r s j).card =
      Fintype.card (Perm n) * B.card := by
  classical
  rw [← sum_orbit B]
  calc
    _ = ∑ j ∈ range (Fintype.card (Perm n)), ∑ x : Word n,
        if x ∈ threshold B r s j then 1 else 0 := by simp
    _ = ∑ x : Word n, ∑ j ∈ range (Fintype.card (Perm n)),
        if x ∈ threshold B r s j then 1 else 0 := sum_comm
    _ = _ := sum_congr rfl fun x _ ↦ by rw [← card_filter, threshold_count support]

/-- Every labelled separated family in two prescribed phases is matched or
exceeded by a separated union of whole digit types in those same phases. -/
theorem exists_type_union {B : Finset (Word n)} {r s : Phase k}
    (sep : KSeparated (B : Set (Word n)) k) (support : B ⊆ family n k r ∪ family n k s) :
    ∃ (C : Finset (Word n)) (T : Finset FibreTypes.Counts),
      (∀ x, x ∈ C ↔ typeOf x ∈ T) ∧ KSeparated (C : Set (Word n)) k ∧
      C ⊆ family n k r ∪ family n k s ∧ B.card ≤ C.card := by
  classical
  let J := range (Fintype.card (Perm n))
  have nonempty : J.Nonempty := ⟨0, mem_range.mpr Fintype.card_pos⟩
  have totals : ∑ _j ∈ J, B.card ≤ ∑ j ∈ J, (threshold B r s j).card := by
    simp [J, sum_threshold_card support]
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le nonempty totals
  let C := threshold B r s j
  refine ⟨C, C.image typeOf, ?_, threshold_separated sep r s j, threshold_subset B r s j, hj⟩
  intro x
  constructor
  · exact fun hx ↦ mem_image_of_mem _ hx
  · intro hx
    obtain ⟨y, hy, ht⟩ := mem_image.mp hx
    exact (threshold_same_type B r s j ht).mp hy

end WeightedChains.DThree.TwoPhaseRounding
