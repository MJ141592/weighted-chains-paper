import WeightedChains.DThree.CliqueCover

/-! A reset changes all coordinates of a face from three to zero. The
three other increments in a window of four edges can share one coordinate
of the same face. This realizes every possible position of the reset. -/

namespace WeightedChains.DThree.FiveResidueClock

open WeightedChains.Cube WeightedChains.DThree.Eventual
open WeightedChains.DThree.TriangleCoupling Finset

/-- The marked digit just before the reset is three, and just after it is zero. -/
def digit (j : Fin 4) (i : Fin 5) : Fin 4 :=
  if h : i.val ≤ j.val then ⟨3 + i.val - j.val, by omega⟩
  else ⟨i.val - (j.val + 1), by omega⟩

/-- Outside the face the word is fixed. Its unmarked face coordinates
are all three before the reset and all zero afterwards. -/
def word {n : ℕ} (S : Finset (Fin n)) (a : Fin n) (x : Word n)
    (j : Fin 4) (i : Fin 5) : Word n :=
  fun p ↦ if p = a then digit j i else
    if p ∈ S then (if i.val ≤ j.val then 3 else 0) else x p

private theorem rank_formula {n : ℕ} (S : Finset (Fin n)) {a : Fin n} (ha : a ∈ S)
    (x : Word n) (j : Fin 4) (i : Fin 5) :
    rank (word S a x j i) + (j.val+1) =
      (∑ p ∈ univ \ S, (x p).val) + i.val +
        (if i.val ≤ j.val then 3*S.card+1 else 0) := by
  have split := sum_sdiff (M := ℕ) (f := fun p ↦ (word S a x j i p).val)
    (subset_univ S)
  have outside : (∑ p ∈ univ \ S, (word S a x j i p).val) =
      ∑ p ∈ univ \ S, (x p).val := by
    apply sum_congr rfl
    intro p hp
    have h := (mem_sdiff.mp hp).2
    simp [word, h, show p ≠ a by rintro rfl; exact h ha]
  have rest : (∑ p ∈ S.erase a, (word S a x j i p).val) =
      ∑ _p ∈ S.erase a, (if i.val ≤ j.val then 3 else 0 : ℕ) := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hne, hs⟩ := mem_erase.mp hp
    by_cases h : i.val ≤ j.val <;> simp [word, hne, hs, h]
  unfold rank
  rw [← split, outside, ← sum_erase_add S _ ha, rest, sum_const, nsmul_eq_mul,
    card_erase_of_mem ha]
  have pos := card_pos.mpr ⟨a, ha⟩
  by_cases h : i.val ≤ j.val <;> simp [word, digit, h] <;> omega

/-- Every slot advances the residue by one, including the reset. -/
theorem phase_word {n : ℕ} (S : Finset (Fin n)) {a : Fin n} (ha : a ∈ S)
    (x : Word n) (j : Fin 4) (i : Fin 5) :
    phase S.card (word S a x j i) = phase S.card (word S a x j 0) + i.val := by
  have calcPhase (h : Fin 5) :
      phase S.card (word S a x j h) + ((j.val+1 : ℕ) : Phase S.card) =
      ((∑ p ∈ univ \ S, (x p).val : ℕ) : Phase S.card) + h.val := by
    have eq := congrArg (fun v : ℕ ↦ (v : Phase S.card)) (rank_formula S ha x j h)
    have zero : ((3*S.card+1 : ℕ) : Phase S.card) = 0 := ZMod.natCast_self _
    by_cases before : h.val ≤ j.val
    · rw [if_pos before] at eq
      simpa only [phase, Nat.cast_add (∑ p ∈ univ \ S, (x p).val) h.val,
        Nat.cast_add _ (3*S.card+1), zero, add_zero, Nat.cast_add] using eq
    · simpa only [phase, before, if_false, Nat.add_zero, Nat.cast_add] using eq
  have start := calcPhase 0
  simp only [Fin.val_zero, Nat.cast_zero, add_zero] at start
  have ht := calcPhase i
  rw [← start] at ht
  exact add_right_cancel (ht.trans (add_right_comm ..))

private theorem comparable {n : ℕ} (S : Finset (Fin n)) (a : Fin n)
    (x : Word n) (j : Fin 4) {i h : Fin 5} (lt : i < h) :
    word S a x j i ≤ word S a x j h ∨ word S a x j h ≤ word S a x j i := by
  have ih : i.val < h.val := lt
  by_cases pre : i.val ≤ j.val
  · by_cases both : h.val ≤ j.val
    · left
      intro p
      by_cases ha : p = a <;> by_cases hs : p ∈ S <;>
        simp [word, digit, ha, hs, pre, both, Fin.le_def] <;> omega
    · right
      intro p
      by_cases ha : p = a <;> by_cases hs : p ∈ S <;>
        simp [word, digit, ha, hs, pre, both, Fin.le_def] <;> omega
  · have post : ¬h.val ≤ j.val := by omega
    left
    intro p
    by_cases ha : p = a <;> by_cases hs : p ∈ S <;>
      simp [word, digit, ha, hs, pre, post, Fin.le_def] <;> omega

/-- Every pair of different slots is a conflict, for all four possible
positions of the reset. A face of size at least two has distinct endpoints. -/
theorem word_conflict {n : ℕ} (S : Finset (Fin n)) {a : Fin n} (ha : a ∈ S)
    (size : 2 ≤ S.card) (x : Word n) (j : Fin 4) {i h : Fin 5} (lt : i < h) :
    WordConflict S.card (word S a x j i) (word S a x j h) := by
  refine ⟨?_, comparable S a x j lt, ?_⟩
  · intro eq
    have e := congrArg rank eq
    have first := rank_formula S ha x j i
    have last := rank_formula S ha x j h
    have ih : i.val < h.val := lt
    split_ifs at first last <;> omega
  · apply card_le_card
    intro p hp
    have diff := (mem_filter.mp hp).2
    by_contra hs
    have ne : p ≠ a := by rintro rfl; exact hs ha
    exact diff (by simp [word, ne, hs])

end WeightedChains.DThree.FiveResidueClock
