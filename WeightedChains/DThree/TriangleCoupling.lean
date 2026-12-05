import WeightedChains.DThree.BitGridTheory

/-!
# Integer couplings on three rank residues

A row specifies three vertices and a natural multiplicity. If every occupied
row is a conflict triangle, it meets an independent family in at most one
slot. Prescribing the three marginal laws therefore bounds the sum of the
three selected proportions. All counts and comparisons below are integral.
-/

namespace WeightedChains.DThree.TriangleCoupling

open Finset WeightedChains.Cube WeightedChains.DThree.Eventual
open WeightedChains.DThree.BitCountConflict

/-- Rows may be repeated or have zero mass. A sparse list can use its indices
as the row type. -/
structure Table (ι α : Type*) where
  vertex : ι → Fin 3 → α
  mass : ι → ℕ

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

def Table.total (T : Table ι α) : ℕ := ∑ t, T.mass t

def Table.marginal (T : Table ι α) (i : Fin 3) (x : α) : ℕ :=
  ∑ t, if T.vertex t i = x then T.mass t else 0

/-- The marginal at a vertex has the same proportion as its weight on the
corresponding side. Cross multiplication allows any common integral scale. -/
structure Table.Certifies (T : Table ι α) (side : Fin 3 → Finset α)
    (weight : α → ℕ) (conflict : α → α → Prop) : Prop where
  positive : 0 < T.total
  onSide : ∀ t, 0 < T.mass t → ∀ i, T.vertex t i ∈ side i
  triangle : ∀ t, 0 < T.mass t → ∀ i j, i < j → conflict (T.vertex t i) (T.vertex t j)
  marginal_eq : ∀ i x, x ∈ side i →
    T.marginal i x * (∑ y ∈ side i, weight y) = T.total * weight x

/-- The three selected proportions sum to at most one, after multiplication
by the product of the three side sizes. -/
def Normalized (chosen width : Fin 3 → ℕ) : Prop :=
  chosen 0 * width 1 * width 2 + chosen 1 * width 0 * width 2 +
    chosen 2 * width 0 * width 1 ≤ width 0 * width 1 * width 2

theorem Table.Certifies.side_nonempty {T : Table ι α} {side : Fin 3 → Finset α}
    {weight : α → ℕ} {conflict : α → α → Prop}
    (h : T.Certifies side weight conflict) (i : Fin 3) : (side i).Nonempty := by
  obtain ⟨t, _, ht⟩ := sum_pos_iff.mp h.positive
  exact ⟨T.vertex t i, h.onSide t ht i⟩

private theorem sum_marginal (T : Table ι α) (i : Fin 3) (S : Finset α) :
    ∑ x ∈ S, T.marginal i x = ∑ t, if T.vertex t i ∈ S then T.mass t else 0 := by
  simp only [Table.marginal]
  rw [sum_comm]
  exact sum_congr rfl fun t _ ↦ sum_ite_eq S (T.vertex t i) _

/-- Double-count the mass of the selected vertices in each of the three
sides. The selected set may also contain vertices outside the sides. -/
theorem Table.Certifies.normalized {T : Table ι α} {side : Fin 3 → Finset α}
    {weight : α → ℕ} {conflict : α → α → Prop}
    (h : T.Certifies side weight conflict) (B : Finset α)
    (independent : ∀ x ∈ B, ∀ y ∈ B, ¬conflict x y) :
    Normalized (fun i ↦ ∑ x ∈ side i ∩ B, weight x) (fun i ↦ ∑ x ∈ side i, weight x) := by
  let chosen (i : Fin 3) := ∑ x ∈ side i ∩ B, weight x
  let width (i : Fin 3) := ∑ x ∈ side i, weight x
  let counted (i : Fin 3) := ∑ x ∈ side i ∩ B, T.marginal i x
  have marginal (i : Fin 3) : counted i * width i = T.total * chosen i := by
    dsimp only [counted, chosen, width]
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun x hx ↦ h.marginal_eq i x (mem_inter.mp hx).1
  have packed : ∑ i, counted i ≤ T.total := by
    simp only [counted, sum_marginal, Table.total]
    rw [sum_comm]
    apply sum_le_sum
    intro t _
    by_cases empty : T.mass t = 0
    · simp [empty]
    let hits := (univ : Finset (Fin 3)).filter fun i ↦ T.vertex t i ∈ side i ∩ B
    have incompatible (i j : Fin 3) (lt : i < j) (hi : i ∈ hits) (hj : j ∈ hits) : False :=
      independent _ (mem_inter.mp (mem_filter.mp hi).2).2 _
        (mem_inter.mp (mem_filter.mp hj).2).2 (h.triangle t (Nat.pos_of_ne_zero empty) i j lt)
    have one : hits.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (incompatible i j lt hi hj).elim
      · exact eq
      · exact (incompatible j i gt hj hi).elim
    simpa only [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, one_mul, hits] using
      (Nat.mul_le_mul_right (T.mass t) one)
  rw [Fin.sum_univ_three] at packed
  change Normalized chosen width
  unfold Normalized
  apply Nat.le_of_mul_le_mul_left _ h.positive
  calc
    _ = (T.total * chosen 0) * (width 1 * width 2) +
        (T.total * chosen 1) * (width 0 * width 2) +
        (T.total * chosen 2) * (width 0 * width 1) := by ring
    _ = (counted 0 + counted 1 + counted 2) * (width 0 * width 1 * width 2) := by
      rw [← marginal, ← marginal, ← marginal]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ packed

/-- If each side has size at most `M`, its normalized inequality bounds the
sum of the three selected sizes by `M`. -/
theorem Normalized.sum_le {chosen width : Fin 3 → ℕ} (h : Normalized chosen width)
    {M : ℕ} (pos : ∀ i, 0 < width i) (bound : ∀ i, width i ≤ M) :
    chosen 0 + chosen 1 + chosen 2 ≤ M := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (pos 0) (pos 1)) (pos 2))
  calc
    _ = (chosen 0 * width 1 * width 2) * width 0 +
        (chosen 1 * width 0 * width 2) * width 1 +
        (chosen 2 * width 0 * width 1) * width 2 := by ring
    _ ≤ (chosen 0 * width 1 * width 2) * M + (chosen 1 * width 0 * width 2) * M +
        (chosen 2 * width 0 * width 1) * M := by
      exact add_le_add (add_le_add (Nat.mul_le_mul_left _ (bound 0))
        (Nat.mul_le_mul_left _ (bound 1))) (Nat.mul_le_mul_left _ (bound 2))
    _ ≤ _ := by
      rw [← add_mul, ← add_mul]
      exact (Nat.mul_le_mul_right M h).trans_eq (Nat.mul_comm _ _)

/-- A family supported on the three sides is bounded by the largest side. -/
theorem card_le_largest {side : Fin 3 → Finset α} {B : Finset α}
    (support : B ⊆ side 0 ∪ side 1 ∪ side 2) (occupied : ∀ i, (side i).Nonempty)
    (h : Normalized (fun i ↦ (side i ∩ B).card) (fun i ↦ (side i).card)) :
    B.card ≤ max (side 0).card (max (side 1).card (side 2).card) := by
  have subset : B ⊆ (side 0 ∩ B) ∪ (side 1 ∩ B) ∪ (side 2 ∩ B) := by
    intro x hx
    have hs := support hx
    simp only [mem_union, mem_inter, hx, and_true] at hs ⊢
    exact hs
  calc
    _ ≤ _ := card_le_card subset
    _ ≤ ((side 0 ∩ B).card + (side 1 ∩ B).card) + (side 2 ∩ B).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ _ := h.sum_le (fun i ↦ card_pos.mpr (occupied i)) (fun i ↦ by
      fin_cases i
      · exact le_max_left ..
      · exact (le_max_left ..).trans (le_max_right ..)
      · exact (le_max_right ..).trans (le_max_right ..))

/-- Two distinct comparable words at Hamming distance at most `k`. -/
def WordConflict {n : ℕ} (k : ℕ) (x y : Word n) : Prop :=
  x ≠ y ∧ (x ≤ y ∨ y ≤ x) ∧ hammingDistance x y ≤ k

/-- A table with uniform per-word marginals controls every labelled separated
family, for arbitrary dimension, separation, and three prescribed residues. -/
theorem normalized_of_word_table {n k : ℕ} {r : Fin 3 → Phase k}
    {T : Table ι (Word n)}
    (h : T.Certifies (fun i ↦ family n k (r i)) (fun _ ↦ 1) (WordConflict k))
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k) :
    Normalized (fun i ↦ (family n k (r i) ∩ B).card) (fun i ↦ (family n k (r i)).card) := by
  have independent (x : Word n) (hx : x ∈ B) (y : Word n) (hy : y ∈ B) : ¬WordConflict k x y := by
    rintro ⟨ne, le | ge, near⟩
    · exact near.not_gt (sep hx hy le ne)
    · rw [hammingDistance_comm] at near
      exact near.not_gt (sep hy hx ge ne.symm)
  simpa using h.normalized B independent

/-- The largest of three coupled word residues attains the maximum size for
separated families supported on their union. -/
theorem card_le_largest_of_word_table {n k : ℕ} {r : Fin 3 → Phase k}
    {T : Table ι (Word n)}
    (h : T.Certifies (fun i ↦ family n k (r i)) (fun _ ↦ 1) (WordConflict k))
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (support : B ⊆ family n k (r 0) ∪ family n k (r 1) ∪ family n k (r 2)) :
    B.card ≤ max (family n k (r 0)).card (max (family n k (r 1)).card (family n k (r 2)).card) :=
  card_le_largest support h.side_nonempty (normalized_of_word_table h sep)

/-- The bit-count cells belonging to one rank residue. -/
def phaseCells (n k : ℕ) (r : Phase k) : Finset BitGrid.Cell :=
  (BitGrid.grid n).filter fun p ↦ ((2 * p.1 + p.2 : ℕ) : Phase k) = r

theorem words_phaseCells (n k : ℕ) (r : Phase k) :
    BitGrid.words n (phaseCells n k r) = family n k r := by
  ext x
  simp only [BitGrid.mem_words, phaseCells, mem_filter, BitGrid.mem_grid, bits_inGrid,
    true_and, mem_family, phase, rank_eq]

theorem card_family_eq_cell_sum (n k : ℕ) (r : Phase k) :
    (family n k r).card = ∑ p ∈ phaseCells n k r, BitGrid.weight n p := by
  rw [← words_phaseCells]
  exact BitGrid.card_words (filter_subset ..)

/-- The two orientations of the exact conflict test on distinct bit-count cells. -/
def CellConflict (k : ℕ) (p q : BitGrid.Cell) : Prop :=
  p ≠ q ∧ (Step k p q ∨ Step k q p)

/-- A table with binomial-product cell marginals controls the labelled word
counts of every separated family whose membership depends on its bit counts. -/
theorem normalized_of_cell_table {n k : ℕ} {r : Fin 3 → Phase k} {T : Table ι BitGrid.Cell}
    (h : T.Certifies (fun i ↦ phaseCells n k (r i)) (BitGrid.weight n) (CellConflict k))
    {B : Finset (Word n)} (det : BitGrid.Determined B) (sep : KSeparated (B : Set (Word n)) k) :
    Normalized (fun i ↦ (family n k (r i) ∩ B).card) (fun i ↦ (family n k (r i)).card) := by
  let S := B.image bits
  have words : BitGrid.words n S = B := BitGrid.words_image det
  have indep := (BitGrid.independent_iff (BitGrid.image_subset n B)).mpr (words ▸ sep)
  have conflict (p : BitGrid.Cell) (hp : p ∈ S) (q : BitGrid.Cell) (hq : q ∈ S) :
      ¬CellConflict k p q := by
    rintro ⟨ne, step | step⟩
    · exact ne (indep hp hq step)
    · exact ne (indep hq hp step).symm
  have subset (i : Fin 3) : phaseCells n k (r i) ⊆ BitGrid.grid n := filter_subset ..
  have chosen (i : Fin 3) : (∑ p ∈ phaseCells n k (r i) ∩ S, BitGrid.weight n p) =
      (family n k (r i) ∩ B).card := by
    rw [← BitGrid.card_words (inter_subset_left.trans (subset i)),
      ← words_phaseCells, ← words]
    congr 1
    ext x
    simp
  simpa only [chosen, ← card_family_eq_cell_sum] using h.normalized S conflict

/-- The corresponding maximum for separated unions of whole bit-count cells. -/
theorem card_le_largest_of_cell_table {n k : ℕ} {r : Fin 3 → Phase k} {T : Table ι BitGrid.Cell}
    (h : T.Certifies (fun i ↦ phaseCells n k (r i)) (BitGrid.weight n) (CellConflict k))
    {B : Finset (Word n)} (det : BitGrid.Determined B) (sep : KSeparated (B : Set (Word n)) k)
    (support : B ⊆ family n k (r 0) ∪ family n k (r 1) ∪ family n k (r 2)) :
    B.card ≤ max (family n k (r 0)).card (max (family n k (r 1)).card (family n k (r 2)).card) := by
  apply card_le_largest support _ (normalized_of_cell_table h det sep)
  intro i
  obtain ⟨p, hp⟩ := h.side_nonempty i
  have inside := (BitGrid.mem_grid p n).mp (mem_filter.mp hp).1
  apply card_pos.mp
  rw [card_family_eq_cell_sum]
  exact sum_pos_iff.mpr ⟨p, hp, Nat.mul_pos (Nat.choose_pos inside.1) (Nat.choose_pos inside.2)⟩

end WeightedChains.DThree.TriangleCoupling
