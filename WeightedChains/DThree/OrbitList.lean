import WeightedChains.DThree.LabelledOrbitBound

/-! Summing the simultaneous occupancy estimate on a list of labelled words. -/

namespace WeightedChains.DThree.OrbitList

open WeightedChains.Cube WeightedChains.DThree.Diagonal Finset LabelledOrbitBound

private theorem card_le_one_add_pairs {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    S.card ≤ 1 + S.offDiag.card := by
  rw [offDiag_card, ← Nat.mul_sub_one]
  rcases S.card with _ | c
  · simp
  cases c <;> simp
  nlinarith

/-- The expected occupancies of a list add to at most one plus the sum of all
ordered-pair collision probabilities. The integral statement clears the
denominator given by the size of the permutation group. -/
theorem sum_orbitSum_le {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset (Word n)) (x : ι → Word n) :
    ∑ i, orbitSum B (x i) ≤ Fintype.card (Perm n) +
      ∑ p ∈ (univ : Finset ι).offDiag, (hits B (x p.1) (x p.2)).card := by
  classical
  let S (π : Perm n) := univ.filter fun i ↦ rotate π (x i) ∈ B
  have each (π : Perm n) : (S π).offDiag =
      (univ : Finset ι).offDiag.filter
        (fun p ↦ rotate π (x p.1) ∈ B ∧ rotate π (x p.2) ∈ B) := by
    ext p
    simp [S, and_left_comm, and_comm]
  have total : ∑ π, (S π).card = ∑ i, orbitSum B (x i) := by
    simp only [S, card_filter, orbitSum, marks]
    rw [sum_comm]
  have pairs : ∑ π, (S π).offDiag.card =
      ∑ p ∈ (univ : Finset ι).offDiag, (hits B (x p.1) (x p.2)).card := by
    simp only [each, hits, card_filter]
    rw [sum_comm]
  have h := sum_le_sum (s := (univ : Finset (Perm n))) (fun π _ ↦ card_le_one_add_pairs (S π))
  simpa only [total, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_id, pairs] using h

/-- A list of distinct comparable types with distance at most `d` has total
orbit occupancy at most one plus the displayed polynomial error, after
dividing by the common factor `s ^ 6 * Fintype.card (Perm n)`. -/
theorem bounded_list {n k d s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (x : ι → Word n) (inj : Function.Injective x)
    (ordered : ∀ i j, x i ≤ x j ∨ x j ≤ x i)
    (near : ∀ i j, typeDistance (x i) (x j) ≤ d) (budget : d + 2*(s-1) ≤ k) :
    (∑ i, orbitSum B (x i)) * s^6 ≤
      (s^6 + ((univ : Finset ι).offDiag.card)*30*d^3) * Fintype.card (Perm n) := by
  have oriented {i j} (le : x i ≤ x j) (ne : i ≠ j) :
      (hits B (x i) (x j)).card * s^6 ≤ 30*d^3 * Fintype.card (Perm n) := by
    have h := near i j
    have small := card_hits sep le (fun eq ↦ ne (inj eq)) (by omega : typeDistance (x i) (x j) + 2*(s-1) ≤ k)
    exact small.trans (by gcongr)
  have pair (p : ι × ι) (hp : p ∈ (univ : Finset ι).offDiag) :
      (hits B (x p.1) (x p.2)).card * s^6 ≤ 30*d^3 * Fintype.card (Perm n) := by
    have ne := (mem_offDiag.mp hp).2.2
    rcases ordered p.1 p.2 with le | le
    · exact oriented le ne
    · simpa only [hits, and_comm] using oriented le ne.symm
  have h := Nat.mul_le_mul_right (s^6) (sum_orbitSum_le B x)
  rw [Nat.add_mul, sum_mul (univ : Finset ι).offDiag] at h
  have h' := h.trans (Nat.add_le_add_left (sum_le_sum pair) _)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at h'
  exact h'.trans_eq (by ring)

end WeightedChains.DThree.OrbitList
