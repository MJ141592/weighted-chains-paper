import WeightedChains.DThree.SquareSortedTypes

/-! Packed explicit type cliques for the square at dimension 121. An occupied
slot gives the active type at its rank on a common eleven-coordinate face. -/

namespace WeightedChains.DThree.SquareElevenRow

open WeightedChains.Cube WeightedChains.DThree.FibreTypes
open WeightedChains.DThree.SquareSortedTypes Finset

private structure Digits where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving BEq, ReflBEq, LawfulBEq

private def Digits.toCounts (u : Digits) : Counts := quad u.a u.b u.c u.d

private def readCounts (t : Counts) : Digits := ⟨t 0, t 1, t 2, t 3⟩

private theorem toCounts_read (t : Counts) : (readCounts t).toCounts = t := by
  funext i
  fin_cases i <;> rfl

private theorem read_toCounts (u : Digits) : readCounts u.toCounts = u := rfl

private def Digits.add (z u : Digits) : Digits :=
  ⟨z.a + u.a, z.b + u.b, z.c + u.c, z.d + u.d⟩

private theorem add_toCounts (z u : Digits) :
    (z.add u).toCounts = z.toCounts + u.toCounts := by
  funext i
  fin_cases i <;> rfl

private def Digits.rank (u : Digits) := u.b + 2*u.c + 3*u.d

private theorem rank_add (z u : Digits) : (z.add u).rank = z.rank + u.rank := by
  dsimp only [Digits.add, Digits.rank]
  omega

private def Digits.mass (u : Digits) := u.a + u.b + u.c + u.d

private theorem sum_toCounts (u : Digits) : ∑ i, u.toCounts i = u.mass := by
  rw [Fin.sum_univ_four]
  rfl

private def unpack (total bits base code : ℕ) : Digits :=
  let a := code % base
  let bc := code >>> bits
  let b := bc % base
  let c := bc >>> bits
  ⟨a, b, c, total - (a + b + c)⟩

private def exterior (code : ℕ) := unpack 110 7 128 code

private def active (entry : ℕ) := unpack 11 4 16 (entry - 1)

/-- A zero twelve-bit entry marks an absent local rank. -/
def entry (slots rank : ℕ) : ℕ := (slots >>> (12*rank)) % 4096

private def Digits.tailLE (u v : Digits) : Bool :=
  Nat.ble (u.b + u.c + u.d) (v.b + v.c + v.d) &&
    Nat.ble (u.c + u.d) (v.c + v.d) && Nat.ble u.d v.d

private theorem tail_sound {u v : Digits} (h : u.tailLE v = true) :
    TailLE u.toCounts v.toCounts := by
  change u.b + u.c + u.d ≤ v.b + v.c + v.d ∧ u.c + u.d ≤ v.c + v.d ∧ u.d ≤ v.d
  simpa only [Digits.tailLE, Bool.and_eq_true, Nat.ble_eq, and_assoc] using h

private def scan (slots : ℕ) : ℕ → Digits → Bool
  | 0, _ => true
  | n+1, upper =>
    let e := entry slots n
    if e = 0 then scan slots n upper else
      let u := active e
      (u.mass == 11) && (u.rank == n) && u.tailLE upper && scan slots n u

/-- Scan the local ranks downwards. Comparing each occupied slot to the
previous occupied slot suffices by transitivity of the three tail inequalities. -/
def valid (zCode slots : ℕ) : Bool :=
  ((exterior zCode).mass == 110) && scan slots 34 ⟨0, 0, 0, 11⟩

private structure Checked (slots n : ℕ) (upper : Digits) : Prop where
  point : ∀ i < n, entry slots i ≠ 0 →
    (active (entry slots i)).mass = 11 ∧ (active (entry slots i)).rank = i ∧
      TailLE (active (entry slots i)).toCounts upper.toCounts
  ordered : ∀ i j, i < j → j < n → entry slots i ≠ 0 → entry slots j ≠ 0 →
    TailLE (active (entry slots i)).toCounts (active (entry slots j)).toCounts

private theorem scan_sound {slots n : ℕ} {upper : Digits} (h : scan slots n upper = true) :
    Checked slots n upper := by
  induction n generalizing upper with
  | zero => exact ⟨fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    by_cases he : entry slots n = 0
    · have sub := ih (by simpa only [scan, he, if_pos] using h : scan slots n upper = true)
      have lt {i} (hi : i < n+1) (hne : entry slots i ≠ 0) : i < n := by
        have ne : i ≠ n := fun e ↦ hne (e ▸ he)
        omega
      exact ⟨fun i hi hne ↦ sub.point i (lt hi hne) hne,
        fun i j hij hj hi' hj' ↦ sub.ordered i j hij (lt hj hj') hi' hj'⟩
    · simp only [scan, if_neg he, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hm, hr⟩, ht⟩, hs⟩ := h
      have top := tail_sound ht
      have sub := ih hs
      constructor
      · intro i hi hn
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lo | rfl
        · obtain ⟨m, r, le⟩ := sub.point i lo hn
          exact ⟨m, r, le.trans top⟩
        · exact ⟨hm, hr, top⟩
      · intro i j hij hj hni hnj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lo | rfl
        · exact sub.ordered i j hij lo hni hnj
        · exact (sub.point i hij hni).2.2

private def occupied (slots n : ℕ) : Finset ℕ :=
  (range n).filter fun i ↦ entry slots i ≠ 0

private def activeTypes (slots : ℕ) : Finset Counts :=
  (occupied slots 34).image fun i ↦ (active (entry slots i)).toCounts

/-- The global types in a packed row are translates by one exterior type. -/
def row (zCode slots : ℕ) : Finset Counts :=
  (activeTypes slots).image fun u ↦ (exterior zCode).toCounts + u

private theorem mem_occupied {slots n i : ℕ} :
    i ∈ occupied slots n ↔ i < n ∧ entry slots i ≠ 0 := by
  simp [occupied]

/-- A valid packed row has one simultaneous labelling on its eleven-dimensional face. -/
theorem realizable {zCode slots : ℕ} (h : valid zCode slots = true) :
    SquareOrbitCover.Realizable 121 11 (row zCode slots) := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  have good := scan_sound h.2
  apply realizable_translate (by norm_num)
  · exact (sum_toCounts _).trans h.1
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨hi, he⟩ := mem_occupied.mp hi
    exact (sum_toCounts _).trans (good.point i hi he).1
  · intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨hi, hni⟩ := mem_occupied.mp hi
    obtain ⟨hj, hnj⟩ := mem_occupied.mp hj
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact Or.inl (good.ordered i j lt hj hni hnj)
    · exact Or.inl (TailLE.refl _)
    · exact Or.inr (good.ordered j i gt hi hnj hni)

/-- Look up just the slot at the difference of the global and exterior ranks. -/
def contains (zCode slots a b c d : ℕ) : Bool :=
  let z := exterior zCode
  let t : Digits := ⟨a, b, c, d⟩
  let s := t.rank - z.rank
  let e := entry slots s
  Nat.blt s 34 && Nat.blt 0 e && (z.add (active e) == t)

private theorem mem_row {zCode slots : ℕ} {t : Counts} :
    t ∈ row zCode slots ↔ ∃ i < 34, entry slots i ≠ 0 ∧
      (exterior zCode).add (active (entry slots i)) = readCounts t := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨hi, he⟩ := mem_occupied.mp hi
    exact ⟨i, hi, he, by rw [← add_toCounts, read_toCounts]⟩
  · rintro ⟨i, hi, he, eq⟩
    refine mem_image.mpr ⟨_, mem_image.mpr ⟨i, mem_occupied.mpr ⟨hi, he⟩, rfl⟩, ?_⟩
    rw [← add_toCounts, eq, toCounts_read]

theorem contains_iff {zCode slots : ℕ} (h : valid zCode slots = true) (t : Counts) :
    contains zCode slots (t 0) (t 1) (t 2) (t 3) = true ↔ t ∈ row zCode slots := by
  let z := exterior zCode
  let s := (readCounts t).rank - z.rank
  change (Nat.blt s 34 && Nat.blt 0 (entry slots s) &&
    (z.add (active (entry slots s)) == readCounts t)) = true ↔ _
  rw [mem_row]
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hi, he⟩, eq⟩
    exact ⟨s, hi, Nat.ne_of_gt he, eq⟩
  · rintro ⟨i, hi, he, eq⟩
    have good := scan_sound (Bool.and_eq_true_iff.mp h).2
    have r := (good.point i hi he).2.1
    have index : s = i := by
      dsimp only [s, z]
      rw [← eq, rank_add, r, Nat.add_sub_cancel_left]
    rw [index]
    exact ⟨⟨hi, Nat.pos_of_ne_zero he⟩, eq⟩

private def countSlots (slots : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countSlots slots n + if entry slots n = 0 then 0 else 1

/-- At most two occupied slots suffice to identify a two-word edge row. -/
def sizeLE2 (slots : ℕ) : Bool := Nat.ble (countSlots slots 34) 2

private theorem countSlots_eq (slots n : ℕ) : countSlots slots n = (occupied slots n).card := by
  induction n with
  | zero => simp [countSlots, occupied]
  | succ n ih =>
    by_cases he : entry slots n = 0 <;>
      simp [countSlots, ih, occupied, range_add_one, filter_insert, he]

theorem card_le_two {zCode slots : ℕ} (h : sizeLE2 slots = true) : (row zCode slots).card ≤ 2 := by
  have bound := Nat.ble_eq.mp h
  rw [countSlots_eq] at bound
  exact card_image_le.trans (card_image_le.trans bound)

end WeightedChains.DThree.SquareElevenRow
