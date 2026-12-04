import WeightedChains.DThree.HighDigits

/-!
# Comparable pairs with prescribed high- and low-bit counts

Write each digit as twice its high bit plus its low bit. A high bit can
only increase along a comparable pair. A low bit can decrease exactly
when its high bit increases. By nesting the sets of changed bits we can
realize these restrictions at the smallest possible Hamming distance.
-/

namespace WeightedChains.DThree.BitCountConflict

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.HighDigits Finset

variable {n k : ℕ}

/-- Number of coordinates with an odd digit. -/
def low (x : Word n) : ℕ := ∑ i, (x i).val % 2

/-- The two bit counts of a word, in high-bit, low-bit order. -/
def bits (x : Word n) : ℕ × ℕ := (high x, low x)

/-- Both bit counts are between zero and the dimension. -/
def InGrid (n : ℕ) (p : ℕ × ℕ) : Prop := p.1 ≤ n ∧ p.2 ≤ n

/-- For changes `a = h' - h` and `b = u' - u` in the integers, the
four bounds are `0 ≤ a ≤ k` and `-a ≤ b ≤ k`. -/
def Step (k : ℕ) (p q : ℕ × ℕ) : Prop :=
  p.1 ≤ q.1 ∧ q.1 ≤ p.1 + k ∧ p.1 + p.2 ≤ q.1 + q.2 ∧ q.2 ≤ p.2 + k

theorem bits_inGrid (x : Word n) : InGrid n (bits x) := by
  have ones : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
  constructor
  · change (∑ i, (x i).val / 2) ≤ n
    refine (sum_le_sum ?_).trans ones.le
    intro i _
    have : (x i).val < 4 := (x i).isLt
    omega
  · change (∑ i, (x i).val % 2) ≤ n
    refine (sum_le_sum ?_).trans ones.le
    intro i _
    omega

theorem rank_eq (x : Word n) : rank x = 2 * (bits x).1 + (bits x).2 := by
  simp only [bits, rank, high, low, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by omega

theorem step_of_words {x y : Word n} (ordered : x ≤ y) (near : hammingDistance x y ≤ k) :
    Step k (bits x) (bits y) := by
  have high_mono : high x ≤ high y :=
    sum_le_sum fun i _ ↦ Nat.div_le_div_right (show (x i).val ≤ (y i).val from ordered i)
  have joint_mono : high x + low x ≤ high y + low y := by
    unfold high low
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have : (x i).val ≤ (y i).val := ordered i
    omega
  have low_bound : low y ≤ low x + hammingDistance x y := by
    simp only [low, hammingDistance, differingCoordinates, card_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases he : x i = y i
    · simp [he]
    · simp only [if_pos he]
      omega
  have high_bound := high_le_add_distance x y
  exact ⟨high_mono, by change high y ≤ high x + k; omega,
    joint_mono, by change low y ≤ low x + k; omega⟩

/-- The first `t` coordinates of the standard coordinate order. -/
def initial (n t : ℕ) : Finset (Fin n) := univ.filter fun i ↦ i.val < t

theorem card_initial {t : ℕ} (ht : t ≤ n) : (initial n t).card = t := by
  by_cases h : t < n
  · have he : initial n t = Iio (⟨t, h⟩ : Fin n) := by
      ext i
      simp [initial, Fin.lt_def]
    rw [he, Fin.card_Iio]
  · obtain rfl : t = n := by omega
    simp [initial]

/-- On a move from `a` to `b` ones, the common ones occupy the last
`min a b` coordinates. The first `a-b` coordinates are the ones lost. -/
private def support (n a b : ℕ) : Finset (Fin n) :=
  initial n (a - b) ∪ (initial n (n - min a b))ᶜ

private theorem mem_support {a b : ℕ} {i : Fin n} :
    i ∈ support n a b ↔ i.val < a - b ∨ n - min a b ≤ i.val := by
  simp [support, initial]

private theorem card_support {a b : ℕ} (ha : a ≤ n) : (support n a b).card = a := by
  have disjoint : Disjoint (initial n (a-b)) (initial n (n-min a b))ᶜ := by
    apply disjoint_left.mpr
    intro i hi
    simp [initial] at hi ⊢
    omega
  rw [support, card_union_of_disjoint disjoint, card_compl, Fintype.card_fin,
    card_initial (by omega), card_initial (by omega)]
  omega

/-- Encode the supports of the high and low bits as a four-letter word. -/
def encode (H U : Finset (Fin n)) : Word n := fun i ↦
  ⟨(if i ∈ H then 2 else 0) + (if i ∈ U then 1 else 0), by
    split <;> split <;> norm_num⟩

theorem bits_encode (H U : Finset (Fin n)) : bits (encode H U) = (H.card, U.card) := by
  have highBit (i : Fin n) : (encode H U i).val / 2 = if i ∈ H then 1 else 0 := by
    by_cases h : i ∈ H <;> by_cases u : i ∈ U <;> simp [encode, h, u]
  have lowBit (i : Fin n) : (encode H U i).val % 2 = if i ∈ U then 1 else 0 := by
    by_cases h : i ∈ H <;> by_cases u : i ∈ U <;> simp [encode, h, u]
  simp [bits, high, low, highBit, lowBit]

/-- The support of the low bit, including both odd digits. -/
def lowSupport (x : Word n) : Finset (Fin n) := univ.filter fun i ↦ (x i).val % 2 = 1

@[simp] theorem lowSupport_encode (H U : Finset (Fin n)) : lowSupport (encode H U) = U := by
  ext i
  simp only [lowSupport, mem_filter, mem_univ, true_and]
  by_cases h : i ∈ H <;> by_cases u : i ∈ U <;> simp [encode, h, u]

/-- The common set of ones in each bit is fixed independently. The changes
in both bits start at coordinate zero, so the smaller change overlaps the
larger one completely. In particular the two low supports are nested, even
when low bits disappear along the move. -/
theorem exists_nested_words_of_step {p q : ℕ × ℕ} (hp : InGrid n p) (hq : InGrid n q)
    (step : Step k p q) :
    ∃ x y : Word n, bits x = p ∧ bits y = q ∧ x ≤ y ∧ hammingDistance x y ≤ k ∧
      (lowSupport x ⊆ lowSupport y ∨ lowSupport y ⊆ lowSupport x) := by
  obtain ⟨h, u⟩ := p
  obtain ⟨h', u'⟩ := q
  obtain ⟨hh, hu⟩ : h ≤ n ∧ u ≤ n := hp
  obtain ⟨hh', hu'⟩ : h' ≤ n ∧ u' ≤ n := hq
  obtain ⟨hinc, hbound, hsum, ubound⟩ :
      h ≤ h' ∧ h' ≤ h + k ∧ h + u ≤ h' + u' ∧ u' ≤ u + k := step
  let x := encode (support n h h') (support n u u')
  let y := encode (support n h' h) (support n u' u)
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_⟩
  · simp [x, bits_encode, card_support hh, card_support hu]
  · simp [y, bits_encode, card_support hh', card_support hu']
  · intro i
    change (x i).val ≤ (y i).val
    simp only [x, y, encode, mem_support, min_comm h' h, min_comm u' u]
    split_ifs <;> omega
  · have included : differingCoordinates x y ⊆ initial n (min k n) := by
      intro i hi
      have diff := (mem_filter.mp hi).2
      simp only [initial, mem_filter, mem_univ, true_and, lt_min_iff]
      refine ⟨?_, i.isLt⟩
      by_contra! past
      apply diff
      apply Fin.ext
      have before (a : ℕ) (ha : a ≤ k) : ¬i.val < a := by omega
      simp only [x, y, encode, mem_support, min_comm h' h, min_comm u' u,
        before (h-h') (by omega), before (h'-h) (by omega),
        before (u-u') (by omega), before (u'-u) (by omega), false_or]
    exact (card_le_card included).trans ((card_initial (min_le_right k n)).le.trans (min_le_left k n))
  · have nested {a b : ℕ} (ab : a ≤ b) : support n a b ⊆ support n b a := by
      intro i hi
      simp only [mem_support, min_comm b a] at hi ⊢
      omega
    simp only [x, y, lowSupport_encode]
    exact (le_total u u').imp (fun le ↦ nested le) (fun le ↦ nested le)

/-- Every directed step is witnessed by nearby comparable words. -/
theorem exists_words_of_step {p q : ℕ × ℕ} (hp : InGrid n p) (hq : InGrid n q)
    (step : Step k p q) :
    ∃ x y : Word n, bits x = p ∧ bits y = q ∧ x ≤ y ∧ hammingDistance x y ≤ k := by
  obtain ⟨x, y, hx, hy, ordered, near, _⟩ := exists_nested_words_of_step hp hq step
  exact ⟨x, y, hx, hy, ordered, near⟩

/-- Exact directed conflict test for two realizable count pairs. Equal
pairs allow the same word as witness. -/
theorem exists_words_iff {p q : ℕ × ℕ} (hp : InGrid n p) (hq : InGrid n q) :
    (∃ x y : Word n, bits x = p ∧ bits y = q ∧ x ≤ y ∧ hammingDistance x y ≤ k) ↔
      Step k p q := by
  constructor
  · rintro ⟨x, y, rfl, rfl, ordered, near⟩
    exact step_of_words ordered near
  · exact exists_words_of_step hp hq

/-- With either order of the words allowed, test both orientations of the
step. At a fixed high count the low count determines the orientation. -/
theorem exists_comparable_iff {p q : ℕ × ℕ} (hp : InGrid n p) (hq : InGrid n q) :
    (∃ x y : Word n, bits x = p ∧ bits y = q ∧
      (x ≤ y ∨ y ≤ x) ∧ hammingDistance x y ≤ k) ↔ Step k p q ∨ Step k q p := by
  constructor
  · rintro ⟨x, y, rfl, rfl, ordered | ordered, near⟩
    · exact Or.inl (step_of_words ordered near)
    · exact Or.inr (step_of_words ordered ((hammingDistance_comm x y) ▸ near))
  · rintro (edge | edge)
    · obtain ⟨x, y, hx, hy, ordered, near⟩ := exists_words_of_step hp hq edge
      exact ⟨x, y, hx, hy, Or.inl ordered, near⟩
    · obtain ⟨y, x, hy, hx, ordered, near⟩ := exists_words_of_step hq hp edge
      exact ⟨x, y, hx, hy, Or.inr ordered, (hammingDistance_comm y x) ▸ near⟩

/-- A family chosen by the two bit counts is separated exactly when its
realizable grid points contain no directed step between distinct points.
Words in a single grid cell have equal ordinary rank. -/
theorem separated_iff (S : Set (ℕ × ℕ)) :
    KSeparated {x : Word n | bits x ∈ S} k ↔
      ∀ p ∈ S, ∀ q ∈ S, InGrid n p → InGrid n q → Step k p q → p = q := by
  constructor
  · intro separated p hp q hq gp gq edge
    obtain ⟨x, y, hx, hy, ordered, near⟩ := exists_words_of_step gp gq edge
    by_contra different
    have ne : x ≠ y := fun e ↦ different (hx.symm.trans ((congrArg bits e).trans hy))
    exact near.not_gt (separated (show bits x ∈ S by rwa [hx])
      (show bits y ∈ S by rwa [hy]) ordered ne)
  · intro independent x y hx hy ordered ne
    by_contra! near
    have same := independent _ hx _ hy (bits_inGrid _) (bits_inGrid _) (step_of_words ordered near)
    have ranks : rank x = rank y := by rw [rank_eq x, rank_eq y, same]
    exact (rank_strictMono ordered ne).ne ranks

end WeightedChains.DThree.BitCountConflict
