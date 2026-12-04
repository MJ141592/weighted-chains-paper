import WeightedChains.DThree.BitGridTheory
import WeightedChains.DThree.BitMaskFlags
import WeightedChains.DThree.Diagonal.OrbitAverage

/-!
# Boolean chains for one labelled bit mask

A family may use the entire support of either bit and the count of the other.
Restrict the labelled mask to the initial segments of a coordinate permutation.
These restrictions are independent count grids, and their weighted average is
the cardinality of the original family.
-/

namespace WeightedChains.DThree.BitMask

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.BitCountConflict
  WeightedChains.DThree.BitGrid WeightedChains.DThree.HighDigits
open WeightedChains.DThree.Diagonal (Perm rotate rotate_distance marks orbitSum sum_orbit)
open Finset

variable {n k : ℕ}

/-- The bit whose coordinate labels are retained. -/
inductive Side
  | high
  | low
  deriving DecidableEq

def Side.count : Side → Cell → ℕ
  | .high, p => p.1
  | .low, p => p.2

def Side.other : Side → Side
  | .high => .low
  | .low => .high

/-- The coordinates where the chosen bit is set. -/
def Side.mask : Side → Word n → Finset (Fin n)
  | .high, x => univ.filter fun i ↦ 2 ≤ (x i).val
  | .low, x => lowSupport x

theorem card_mask (s : Side) (x : Word n) : (s.mask x).card = s.count (bits x) := by
  cases s
  · change (univ.filter (fun i ↦ 2 ≤ (x i).val)).card = ∑ i, (x i).val / 2
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    have bound := (x i).isLt
    split <;> omega
  · change (univ.filter (fun i ↦ (x i).val % 2 = 1)).card = ∑ i, (x i).val % 2
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    split <;> omega

/-- Only the other bit is counted without retaining its labels. -/
def Determined (s : Side) (B : Finset (Word n)) : Prop :=
  ∀ ⦃x y⦄, s.mask x = s.mask y → s.other.count (bits x) = s.other.count (bits y) →
    (x ∈ B ↔ y ∈ B)

theorem Determined.mem_congr {s : Side} {B : Finset (Word n)} (hB : Determined s B)
    {x y : Word n} (masks : s.mask x = s.mask y) (counts : bits x = bits y) :
    x ∈ B ↔ y ∈ B := hB masks (congrArg s.other.count counts)

/-- In particular, every family determined by the two counts is admissible
for either choice of labelled bit. -/
theorem of_counts (s : Side) {B : Finset (Word n)} (hB : BitGrid.Determined B) :
    Determined s B := by
  intro x y hm hc
  have eq := (card_mask s x).symm.trans ((congrArg card hm).trans (card_mask s y))
  cases s
  · exact hB (Prod.ext eq hc)
  · exact hB (Prod.ext hc eq)

theorem bits_rotate (e : Perm n) (x : Word n) : bits (rotate e x) = bits x := by
  apply Prod.ext
  · exact Equiv.sum_comp e fun i ↦ (x i).val / 2
  · exact Equiv.sum_comp e fun i ↦ (x i).val % 2

theorem mem_mask_rotate (s : Side) (e : Perm n) (x : Word n) (i : Fin n) :
    i ∈ s.mask (rotate e x) ↔ e i ∈ s.mask x := by
  cases s <;> simp only [Side.mask, lowSupport, mem_filter, mem_univ, true_and] <;> rfl

/-- The standard representative has both supports initial segments. -/
def canonical (n : ℕ) (p : Cell) : Word n := encode (initial n p.1) (initial n p.2)

theorem bits_canonical {p : Cell} (hp : InGrid n p) : bits (canonical n p) = p := by
  rw [canonical, bits_encode, card_initial hp.1, card_initial hp.2]

theorem mask_canonical (s : Side) (n : ℕ) (p : Cell) :
    s.mask (canonical n p) = initial n (s.count p) := by
  cases s with
  | low => exact lowSupport_encode _ _
  | high =>
    ext i
    change i ∈ univ.filter (fun j ↦ 2 ≤ (canonical n p j).val) ↔ i ∈ initial n p.1
    rw [mem_filter, and_iff_right (mem_univ i)]
    by_cases h : i ∈ initial n p.1 <;> by_cases u : i ∈ initial n p.2 <;> simp [canonical, encode, h, u]

/-- A grid section indexed by the coordinate order for the labelled bit. -/
def chainGrid (B : Finset (Word n)) (e : Perm n) : Finset Cell :=
  (grid n).filter fun p ↦ rotate e (canonical n p) ∈ B

theorem mem_chainGrid {B : Finset (Word n)} {e : Perm n} {p : Cell} :
    p ∈ chainGrid B e ↔ InGrid n p ∧ rotate e (canonical n p) ∈ B := by
  simp only [chainGrid, mem_filter, mem_grid]

theorem chainGrid_subset (B : Finset (Word n)) (e : Perm n) : chainGrid B e ⊆ grid n :=
  filter_subset ..

private theorem mask_chain_mono (s : Side) (e : Perm n) {p q : Cell} (le : s.count p ≤ s.count q) :
    s.mask (rotate e (canonical n p)) ⊆ s.mask (rotate e (canonical n q)) := by
  intro i hi
  simp only [mem_mask_rotate, mask_canonical, initial, mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.trans_le le

private theorem nested_witness (s : Side) {p q : Cell} (hp : InGrid n p) (hq : InGrid n q)
    (step : Step k p q) :
    ∃ x y : Word n, bits x = p ∧ bits y = q ∧ x ≤ y ∧ hammingDistance x y ≤ k ∧
      (s.mask x ⊆ s.mask y ∨ s.mask y ⊆ s.mask x) := by
  obtain ⟨x, y, hx, hy, ordered, near, nested⟩ := exists_nested_words_of_step hp hq step
  refine ⟨x, y, hx, hy, ordered, near, ?_⟩
  cases s with
  | low => exact nested
  | high =>
    left
    intro i hi
    simp only [Side.mask, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.trans (ordered i)

private theorem align_flag (s : Side) (e : Perm n) {x y : Word n} (sub : s.mask x ⊆ s.mask y) :
    ∃ f : Perm n,
      s.mask (rotate f x) = s.mask (rotate e (canonical n (bits x))) ∧
      s.mask (rotate f y) = s.mask (rotate e (canonical n (bits y))) := by
  have le : s.count (bits x) ≤ s.count (bits y) := by
    rw [← card_mask, ← card_mask]
    exact card_le_card sub
  have eqc (z : Word n) : (s.mask (rotate e (canonical n (bits z)))).card = (s.mask z).card := by
    rw [card_mask, bits_rotate, bits_canonical (bits_inGrid z), card_mask]
  obtain ⟨f, hf⟩ := exists_perm_flags (mask_chain_mono s e le) sub (eqc x) (eqc y)
  refine ⟨f, ?_, ?_⟩
  · ext i
    rw [mem_mask_rotate]
    exact (hf i).1.symm
  · ext i
    rw [mem_mask_rotate]
    exact (hf i).2.symm

/-- The comparable witnesses for a directed count step can be relabelled
together so that both full masks agree with the same coordinate chain. -/
theorem chainGrid_independent (s : Side) {B : Finset (Word n)} (hB : Determined s B)
    (sep : KSeparated (B : Set (Word n)) k) (e : Perm n) : Independent k (chainGrid B e) := by
  intro p hp q hq step
  obtain ⟨gp, xp⟩ := mem_chainGrid.mp hp
  obtain ⟨gq, yq⟩ := mem_chainGrid.mp hq
  obtain ⟨x, y, rfl, rfl, ordered, near, nested⟩ := nested_witness s gp gq step
  obtain ⟨f, mx, my⟩ : ∃ f : Perm n,
      s.mask (rotate f x) = s.mask (rotate e (canonical n (bits x))) ∧
      s.mask (rotate f y) = s.mask (rotate e (canonical n (bits y))) := by
    rcases nested with xy | yx
    · exact align_flag s e xy
    · obtain ⟨f, my, mx⟩ := align_flag s e yx
      exact ⟨f, mx, my⟩
  have mem (z : Word n) (hz : rotate e (canonical n (bits z)) ∈ B)
      (m : s.mask (rotate f z) = s.mask (rotate e (canonical n (bits z)))) : rotate f z ∈ B :=
    (hB.mem_congr m (by rw [bits_rotate, bits_rotate, bits_canonical (bits_inGrid z)])).mpr hz
  by_contra ne
  have different : rotate f x ≠ rotate f y := fun he ↦ ne (congrArg bits ((rotate f).injective he))
  have far := sep (mem x xp mx) (mem y yq my) (fun i ↦ ordered (f i)) different
  rw [rotate_distance] at far
  exact near.not_gt far

private theorem exists_align (s : Side) {x y : Word n} (he : bits x = bits y) :
    ∃ e : Perm n, s.mask x = s.mask (rotate e y) := by
  obtain ⟨e, mapped⟩ := Equiv.Perm.exists_map_finset_eq (s.mask x) (s.mask y)
    (by rw [card_mask, card_mask, he])
  refine ⟨e, ?_⟩
  ext i
  rw [mem_mask_rotate, ← mapped]
  simp

/-- Every original word is represented on a section with exactly the same
membership in the family. -/
theorem exists_mem_chainGrid (s : Side) {B : Finset (Word n)} (hB : Determined s B) (x : Word n) :
    ∃ e : Perm n, x ∈ B ↔ bits x ∈ chainGrid B e := by
  obtain ⟨e, hm⟩ := exists_align s (bits_canonical (bits_inGrid x)).symm
  refine ⟨e, ?_⟩
  rw [mem_chainGrid, and_iff_right (bits_inGrid x)]
  exact hB.mem_congr hm (by rw [bits_rotate, bits_canonical (bits_inGrid x)])

theorem eq_words_of_constant_chainGrid (s : Side) {B : Finset (Word n)} (hB : Determined s B)
    {S : Finset Cell} (constant : ∀ e, chainGrid B e = S) : B = words n S := by
  ext x
  obtain ⟨e, he⟩ := exists_mem_chainGrid s hB x
  simpa only [mem_words, constant e] using he

private theorem orbit_eq_of_bits (s : Side) {B : Finset (Word n)} (hB : Determined s B)
    {x y : Word n} (he : bits x = bits y) : orbitSum B x = orbitSum B y := by
  obtain ⟨e, masks⟩ := exists_align s he
  calc
    orbitSum B x = orbitSum B (rotate e y) := by
      apply sum_congr rfl
      intro f _
      have same : s.mask (rotate f x) = s.mask (rotate f (rotate e y)) := by
        ext i
        simp only [mem_mask_rotate, ← masks]
      have mem := hB.mem_congr same (by simpa only [bits_rotate] using he)
      simp only [marks, mem]
    _ = orbitSum B y := Equiv.sum_comp (Equiv.mulLeft e) (fun f ↦ marks B f y)

/-- Averaging the product-binomial grid scores over all coordinate orders
gives exactly the cardinality of the labelled family. -/
theorem chain_average (s : Side) {B : Finset (Word n)} (hB : Determined s B) :
    (∑ e : Perm n, ∑ p ∈ chainGrid B e, weight n p) = Fintype.card (Perm n) * B.card := by
  calc
    _ = ∑ e : Perm n, ∑ x : Word n, marks B e (canonical n (bits x)) := by
      apply sum_congr rfl
      intro e _
      rw [sum_bits n (fun p ↦ marks B e (canonical n p)), chainGrid, sum_filter]
      simp only [marks, mul_ite, mul_one, mul_zero]
    _ = ∑ x : Word n, orbitSum B x := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ orbit_eq_of_bits s hB (bits_canonical (bits_inGrid x))
    _ = _ := sum_orbit B

/-- Every certified bound for the weighted count grid transfers to either
labelled-mask class. Equality forces every coordinate order to attain it. -/
theorem transfer_maximum (s : Side) {B : Finset (Word n)} (hB : Determined s B)
    (sep : KSeparated (B : Set (Word n)) k) {M : ℕ}
    (upper : ∀ S : Finset Cell, S ⊆ grid n → Independent k S → (∑ p ∈ S, weight n p) ≤ M) :
    B.card ≤ M ∧ (B.card = M → ∀ e : Perm n, (∑ p ∈ chainGrid B e, weight n p) = M) := by
  have le (e : Perm n) := upper _ (chainGrid_subset B e) (chainGrid_independent s hB sep e)
  have total := sum_le_sum (s := univ) (fun e _ ↦ le e)
  rw [chain_average s hB, sum_const, card_univ, nsmul_eq_mul] at total
  refine ⟨Nat.le_of_mul_le_mul_left total Fintype.card_pos, ?_⟩
  intro eq e
  apply (sum_eq_sum_iff_of_le (s := univ) (fun f _ ↦ le f)).mp _ e (mem_univ e)
  rw [chain_average s hB, sum_const, card_univ, nsmul_eq_mul, eq]
  simp

/-- The empty mask occurs in every coordinate order. -/
theorem mem_chainGrid_of_zero (s : Side) {B : Finset (Word n)} (hB : Determined s B)
    {p : Cell} (zero : s.count p = 0) (e f : Perm n) :
    p ∈ chainGrid B e ↔ p ∈ chainGrid B f := by
  simp only [mem_chainGrid]
  apply and_congr_right
  intro _
  apply hB.mem_congr
  · ext i
    simp only [mem_mask_rotate, mask_canonical, initial, mem_filter, mem_univ, true_and, zero,
      Nat.not_lt_zero]
  · rw [bits_rotate, bits_rotate]

end WeightedChains.DThree.BitMask
