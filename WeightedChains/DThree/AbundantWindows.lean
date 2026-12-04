import WeightedChains.DThree.SparseCharge
import WeightedChains.DThree.WindowHoles

/-!
# Section sizes through a nonsparse outsider

A block containing at least `2 * k` copies of a suitable endpoint digit forces
a large section of holes. Smaller counts of that digit add up to at most half
its global count. Summing the binary logarithms of the section sizes therefore
gives a lower bound linear in the dimension.
-/

namespace WeightedChains.DThree.AbundantWindows

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

variable {n k : ℕ}

private theorem partition_count (P : Finset (Finset (Fin n)))
    (dis : (P : Set (Finset (Fin n))).PairwiseDisjoint id) (cover : P.biUnion id = univ)
    (p : Fin n → Prop) [DecidablePred p] :
    (∑ T ∈ P, (T.filter p).card) = (univ.filter p).card := by
  have filtered : (P : Set (Finset (Fin n))).PairwiseDisjoint (fun T ↦ T.filter p) :=
    dis.mono fun T ↦ filter_subset p T
  rw [← card_biUnion filtered]
  exact congrArg card (by simpa only [cover, id_eq] using (filter_biUnion P id p).symm)

private theorem digit_budget (P : Finset (Finset (Fin n)))
    (total : ∑ T ∈ P, T.card = n)
    (lower : ∀ T ∈ P, 40000 * k ≤ T.card) (upper : ∀ T ∈ P, T.card ≤ 80000 * k)
    (p : Fin n → Prop) [DecidablePred p] (bits : Finset (Fin n) → ℕ)
    (abundant : n < 10000 * ∑ T ∈ P, (T.filter p).card)
    (rich : ∀ T ∈ P, 2 * k ≤ (T.filter p).card → k ≤ 3 * bits T) :
    n ≤ 10 ^ 10 * ∑ T ∈ P, bits T := by
  have localBound (T) (hT : T ∈ P) :
      20000 * (T.filter p).card ≤ T.card + 4800000000 * bits T := by
    by_cases enough : 2 * k ≤ (T.filter p).card
    · have cost := rich T hT enough
      have count := card_filter_le T p
      have width := upper T hT
      omega
    · have width := lower T hT
      omega
  have bound := sum_le_sum localBound
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, total] at bound
  omega

private theorem gap_cost {d z : ℕ} (long : k ≤ d) (holes : 2 ^ ((d + 2) / 3) ≤ z) :
    k ≤ 3 * Nat.log 2 z := by
  have bits := Nat.le_log_of_pow_le (by omega : 1 < 2) holes
  omega

/-- Through every outsider outside the sparse charge, the total logarithmic
size of the sections of missing words is at least `n / 10^10` for every
partition into blocks of between `40000 * k` and `80000 * k` coordinates. -/
theorem word_budget (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r)
    (good : ¬ SparseCharge.Bad r x) (P : Finset (Finset (Fin n)))
    (dis : (P : Set (Finset (Fin n))).PairwiseDisjoint id) (cover : P.biUnion id = univ)
    (lower : ∀ T ∈ P, 40000 * k ≤ T.card) (upper : ∀ T ∈ P, T.card ≤ 80000 * k) :
    n ≤ 10 ^ 10 * ∑ T ∈ P, Nat.log 2
      (((family n k r \ B).filter fun y ↦ differingCoordinates x y ⊆ T).card) := by
  let bits (T : Finset (Fin n)) := Nat.log 2
    (((family n k r \ B).filter fun y ↦ differingCoordinates x y ⊆ T).card)
  change n ≤ 10 ^ 10 * ∑ T ∈ P, bits T
  have total : (∑ T ∈ P, T.card) = n := by
    simpa only [cover, id_eq, card_univ, Fintype.card_fin] using (card_biUnion dis).symm
  have diff : phase k x ≠ r := fun eq ↦ out (mem_family.mpr eq)
  have gaps : (r - phase k x).val + (phase k x - r).val = 3 * k + 1 := by
    have back := ZMod.neg_val (phase k x - r)
    rw [neg_sub, if_neg (sub_ne_zero.mpr diff)] at back
    have lt := ZMod.val_lt (phase k x - r)
    omega
  by_cases down : (phase k x - r).val ≤ k
  · have abundant : n < 10000 * typeOf x 0 :=
      lt_of_not_ge fun small ↦ good (Or.inl ⟨down, small⟩)
    apply digit_budget P total lower upper (fun i ↦ x i = 0) bits
    · simpa only [partition_count P dis cover, typeOf] using abundant
    · intro T _ enough
      exact gap_cost (by omega : k ≤ (r - phase k x).val)
        (WindowHoles.zero_window_holes B sep r inside out T enough)
  by_cases up : (r - phase k x).val ≤ k
  · have abundant : n < 10000 * typeOf x 3 :=
      lt_of_not_ge fun small ↦ good (Or.inr ⟨up, small⟩)
    apply digit_budget P total lower upper (fun i ↦ x i = 3) bits
    · simpa only [partition_count P dis cover, typeOf] using abundant
    · intro T _ enough
      exact gap_cost (by omega : k ≤ (phase k x - r).val)
        (WindowHoles.three_window_holes B sep r inside out T enough)
  · have far : k ≤ ResidueEdits.phaseGap x r := le_min (by omega) (by omega)
    have blockBound (T) (hT : T ∈ P) : T.card ≤ 10 ^ 10 * bits T := by
      have lo := lower T hT
      have hi := upper T hT
      have cost : k ≤ 3 * bits T := gap_cost far
        (WindowHoles.phase_window_holes B sep r inside out T (by omega))
      omega
    simpa only [← mul_sum, total] using sum_le_sum blockBound

end WeightedChains.DThree.AbundantWindows
