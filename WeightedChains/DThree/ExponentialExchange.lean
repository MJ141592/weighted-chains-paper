import WeightedChains.DThree.AbundantWindows
import WeightedChains.DThree.ProjectionEntropy
import WeightedChains.DThree.WindowPartition

/-!
# Exponential distance from a rank residue

In dimension at least `40000 * k`, a competitive nontrivial exchange
inserts exponentially many words, with an absolute exponent independent of
`k`. The nonsparse outsiders supply a linear total of binary logarithms
of hole-section sizes. Disjoint-block entropy bounds the same total by the
logarithm of the number of outsiders, summed over all outsiders.
-/

namespace WeightedChains.DThree.ExponentialExchange

open Finset WeightedChains.Cube WeightedChains.DThree.Eventual
open ProjectionEntropy

variable {n k : ℕ}

private theorem support_iff {x y : Word n} {T : Finset (Fin n)} :
    differingCoordinates x y ⊆ T ↔ restriction Tᶜ y = restriction Tᶜ x := by
  constructor
  · intro sub
    funext i
    by_contra ne
    exact (mem_compl.mp i.property)
      (sub (mem_filter.mpr ⟨mem_univ _, fun eq ↦ ne eq.symm⟩))
  · intro eq i hi
    by_contra outside
    exact (mem_filter.mp hi).2 (congrFun eq ⟨i, mem_compl.mpr outside⟩).symm

private def sectionSize (H : Finset (Word n)) (T : Finset (Fin n)) (x : Word n) : ℕ :=
  (H.filter fun y ↦ restriction Tᶜ y = restriction Tᶜ x).card

private theorem binary_log_le (z : ℕ) :
    (Nat.log 2 z : ℝ) * Real.log 2 ≤ Real.log z := by
  rcases z with _ | z
  · simp
  · have power : (2 : ℝ) ^ Nat.log 2 (z+1) ≤ (z+1 : ℕ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero z)
    exact (Real.log_pow _ _).symm.trans_le (Real.log_le_log (by positivity) power)

private theorem partition_entropy (X H : Finset (Word n)) (budget : H.card ≤ X.card)
    (P : Finset (Finset (Fin n))) (dis : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hit : ∀ T ∈ P, ∀ x ∈ X, ∃ y ∈ H, restriction Tᶜ y = restriction Tᶜ x) :
    (∑ x ∈ X, ∑ T ∈ P, Real.log (sectionSize H T x)) ≤ X.card * Real.log X.card := by
  have ordered : P.toList.Pairwise Disjoint := by
    apply List.Pairwise.imp_of_mem _ P.nodup_toList
    intro T U hT hU ne
    exact dis (mem_toList.mp hT) (mem_toList.mp hU) ne
  have upper := section_entropy X H budget P.toList ordered (fun T hT ↦ hit T (mem_toList.mp hT))
  rw [sum_map_toList] at upper
  rw [sum_comm]
  exact upper

private theorem power_of_log_budget (X H : Finset (Word n)) (pos : X.Nonempty)
    (P : Finset (Finset (Fin n)))
    (charge : X.card * n ≤ 20000000000 * ∑ x ∈ X, ∑ T ∈ P, Nat.log 2 (sectionSize H T x))
    (entropy : (∑ x ∈ X, ∑ T ∈ P, Real.log (sectionSize H T x)) ≤ X.card * Real.log X.card) :
    2 ^ n ≤ X.card ^ (20000000000 : ℕ) := by
  let bits : ℝ := ∑ x ∈ X, ∑ T ∈ P, (Nat.log 2 (sectionSize H T x) : ℝ)
  have lower : (X.card : ℝ) * n ≤ 20000000000 * bits := by
    dsimp only [bits]
    exact_mod_cast charge
  have cost : bits * Real.log 2 ≤ X.card * Real.log X.card := by
    refine le_trans ?_ entropy
    simp only [bits, sum_mul]
    exact sum_le_sum fun x _ ↦ sum_le_sum fun T _ ↦ binary_log_le (sectionSize H T x)
  have xpos : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr pos
  have logBound : (n : ℝ) * Real.log 2 ≤ 20000000000 * Real.log X.card := by
    apply (mul_le_mul_iff_right₀ xpos).mp
    calc
      _ = ((X.card : ℝ) * n) * Real.log 2 := (mul_assoc ..).symm
      _ ≤ (20000000000 * bits) * Real.log 2 :=
        mul_le_mul_of_nonneg_right lower (Real.log_nonneg (by norm_num))
      _ = 20000000000 * (bits * Real.log 2) := mul_assoc ..
      _ ≤ 20000000000 * (X.card * Real.log X.card) :=
        mul_le_mul_of_nonneg_left cost (by norm_num)
      _ = _ := by ring
  have power : (2 : ℝ) ^ n ≤ (X.card : ℝ) ^ (20000000000 : ℕ) := by
    apply (Real.log_le_log_iff (by positivity) (pow_pos xpos _)).mp
    simpa only [Real.log_pow, Nat.cast_ofNat] using logBound
  exact_mod_cast power

/-- A separated family at least as large as a rank residue, and distinct
from it, has at least `2^(n / 20000000000)` outsiders in real terms. -/
theorem exponential_distance (hk : 2 ≤ k) (dim : 40000 * k ≤ n)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) (r : Phase k)
    (competitive : (family n k r).card ≤ B.card) (other : B ≠ family n k r) :
    2 ^ n ≤ (B \ family n k r).card ^ (20000000000 : ℕ) := by
  let A := family n k r
  let X := B \ A
  let H := A \ B
  let G := X.filter fun x ↦ ¬ SparseCharge.Bad r x
  have outside : X.Nonempty := by
    by_contra! empty
    have sub : B ⊆ A := sdiff_eq_empty_iff_subset.mp empty
    exact other (eq_of_subset_of_card_le sub competitive)
  have budget : H.card ≤ X.card := by
    have hA := card_sdiff_add_card_inter A B
    have hB := card_sdiff_add_card_inter B A
    rw [inter_comm] at hA
    change A.card ≤ B.card at competitive
    change (A \ B).card ≤ (B \ A).card
    omega
  have many : X.card ≤ 2 * G.card := by
    have sparse := SparseCharge.bad_bound B sep r (by omega)
    change 5 * (X.filter (SparseCharge.Bad r)).card ≤ 2 * H.card at sparse
    have split := X.card_filter_add_card_filter_not (SparseCharge.Bad r)
    change (X.filter (SparseCharge.Bad r)).card + G.card = X.card at split
    omega
  obtain ⟨P, dis, cover, widths⟩ := WindowPartition.partition_exists (by omega : 0 < 40000*k) dim
  have lower (T) (hT : T ∈ P) := (widths T hT).1
  have upper (T) (hT : T ∈ P) : T.card ≤ 80000 * k := by
    have bound := (widths T hT).2
    omega
  let bits (x : Word n) := ∑ T ∈ P, Nat.log 2 (sectionSize H T x)
  have word (x) (hx : x ∈ G) : n ≤ 10 ^ 10 * bits x := by
    obtain ⟨inX, good⟩ := mem_filter.mp hx
    obtain ⟨inside, out⟩ := mem_sdiff.mp inX
    simpa only [bits, sectionSize, H, A, support_iff] using
      AbundantWindows.word_budget B sep r inside out good P dis cover lower upper
  have subtotal : G.card * n ≤ 10 ^ 10 * ∑ x ∈ G, bits x := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum] using sum_le_sum word
  have grow : ∑ x ∈ G, bits x ≤ ∑ x ∈ X, bits x :=
    sum_le_sum_of_subset (filter_subset ..)
  refine power_of_log_budget (B \ family n k r) H outside P ?_ ?_
  · change X.card * n ≤ 20000000000 * ∑ x ∈ X, bits x
    calc
      X.card * n ≤ (2 * G.card) * n := Nat.mul_le_mul_right n many
      _ = 2 * (G.card * n) := Nat.mul_assoc ..
      _ ≤ 2 * (10 ^ 10 * ∑ x ∈ G, bits x) := Nat.mul_le_mul_left 2 subtotal
      _ ≤ _ := by omega
  · apply partition_entropy X H budget P dis
    intro T hT x hx
    obtain ⟨inside, out⟩ := mem_sdiff.mp hx
    have size := lower T hT
    have bound := ResidueEdits.local_holes B sep r inside out T (by omega)
    obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) bound)
    obtain ⟨inH, support⟩ := mem_filter.mp hy
    exact ⟨y, inH, support_iff.mp support⟩

end WeightedChains.DThree.ExponentialExchange
