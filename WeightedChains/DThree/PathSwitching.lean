import WeightedChains.DThree.Diagonal.OrbitAverage

/-!
# Switching the labelled slots of increasing digit paths

An increasing path contributes one coordinate for each edge. Transposing
adjacent upper labels at internal digit two and then at internal digit one
leaves one changing coordinate per path, plus one per omitted transposition.
-/

namespace WeightedChains.DThree.PathSwitching

open WeightedChains.Cube WeightedChains.DThree.Diagonal Finset

/-- The only possible internal digits of an increasing four-letter path. -/
inductive Round
  | one
  | two

/-- A nonempty strictly increasing path on the digits zero through three. -/
inductive Path
  | edge (a b : Fin 4) (h : a < b)
  | viaOne (b : Fin 4) (h : 1 < b)
  | viaTwo (a : Fin 4) (h : a < 2)
  | full

namespace Path

abbrev length : Path → ℕ
  | .edge .. => 1
  | .viaOne .. | .viaTwo .. => 2
  | .full => 3

/-- The lower label of each successive edge. -/
def lower : (p : Path) → Fin p.length → Fin 4
  | .edge a _ _ => ![a]
  | .viaOne .. => ![0, 1]
  | .viaTwo a _ => ![a, 2]
  | .full => ![0, 1, 2]

/-- The upper label of each successive edge. -/
def upper : (p : Path) → Fin p.length → Fin 4
  | .edge _ b _ => ![b]
  | .viaOne b _ => ![1, b]
  | .viaTwo .. => ![2, 3]
  | .full => ![1, 2, 3]

def hasSite : Path → Round → Bool
  | .viaOne .., .one | .viaTwo .., .two | .full, _ => true
  | _, _ => false

/-- Transpose the two adjacent slots meeting at the selected internal digit. -/
def transposition : (p : Path) → Round → Equiv.Perm (Fin p.length)
  | .viaOne .., .one | .viaTwo .., .two => Equiv.swap (α := Fin 2) 0 1
  | .full, .one => Equiv.swap (α := Fin 3) 0 1
  | .full, .two => Equiv.swap (α := Fin 3) 1 2
  | _, _ => Equiv.refl _

def switch (p : Path) (r : Round) (take : Bool) : Equiv.Perm (Fin p.length) :=
  if take then p.transposition r else Equiv.refl _

/-- Read upper labels after the digit-two round followed by the digit-one round. -/
def switched (p : Path) (one two : Bool) (i : Fin p.length) : Fin 4 :=
  p.upper (p.switch .two two (p.switch .one one i))

def omission (p : Path) (r : Round) (take : Bool) : ℕ :=
  if p.hasSite r && !take then 1 else 0

theorem lower_le_switched (p : Path) (one two : Bool) (i : Fin p.length) :
    p.lower i ≤ p.switched one two i := by
  cases p <;> cases one <;> cases two <;> fin_cases i <;>
    norm_num [lower, switched, switch, upper, transposition, Equiv.swap_apply_def,
      Matrix.cons_val_zero', Matrix.cons_val_two, Fin.ext_iff] <;> omega

/-- Each path contributes one changing slot and one more for each omitted
internal transposition. In a full path both switches may be selected. -/
theorem changes (p : Path) (one two : Bool) :
    (∑ i, if p.lower i ≠ p.switched one two i then 1 else 0) =
      1 + p.omission .one one + p.omission .two two := by
  cases p <;> cases one <;> cases two <;>
    (first | rw [Fin.sum_univ_one] | rw [Fin.sum_univ_two] | rw [Fin.sum_univ_three]) <;>
    norm_num [lower, switched, switch, upper, transposition, Equiv.swap_apply_def,
      omission, hasSite, Matrix.cons_val_two, Fin.ext_iff] <;>
    (try split_ifs) <;> omega

theorem switch_twice (p : Path) (r : Round) (take : Bool) (i : Fin p.length) :
    p.switch r take (p.switch r take i) = i := by
  cases p <;> cases r <;> cases take <;>
    first | rfl | exact Equiv.swapCore_swapCore _ _ _

theorem switch_xor (p : Path) (r : Round) (a b : Bool) (i : Fin p.length) :
    p.switch r (a ^^ b) i = p.switch r a (p.switch r b i) := by
  cases a <;> cases b <;> first | rfl | exact (p.switch_twice r true i).symm

end Path

/-- A labelled partition of the original coordinates. The type `C` indexes the
stationary coordinates, and `P` indexes the nonempty increasing paths. -/
structure Arrangement {n : ℕ} (x y : Word n) (P C : Type*) where
  path : P → Path
  slot : (C ⊕ (Σ p : P, Fin (path p).length)) ≃ Fin n
  stationary (c : C) : x (slot (.inl c)) = y (slot (.inl c))
  lower (p : P) (j : Fin (path p).length) : x (slot (.inr ⟨p, j⟩)) = (path p).lower j
  upper (p : P) (j : Fin (path p).length) : y (slot (.inr ⟨p, j⟩)) = (path p).upper j

namespace Arrangement

variable {n : ℕ} {x y : Word n} {P C : Type*} (A : Arrangement x y P C)

/-- The chosen transpositions of one internal digit, acting on original slots.
Mask bits on paths without that digit have no effect. -/
def roundPerm (r : Round) (mask : P → Bool) : Perm n :=
  A.slot.permCongr (Equiv.sumCongr (Equiv.refl C)
    (Equiv.sigmaCongrRight (fun p ↦ (A.path p).switch r (mask p))))

@[simp] theorem roundPerm_fixed (r : Round) (mask : P → Bool) (c : C) :
    A.roundPerm r mask (A.slot (.inl c)) = A.slot (.inl c) := by
  simp [roundPerm]

@[simp] theorem roundPerm_slot (r : Round) (mask : P → Bool) (p : P)
    (j : Fin (A.path p).length) :
    A.roundPerm r mask (A.slot (.inr ⟨p, j⟩)) =
      A.slot (.inr ⟨p, (A.path p).switch r (mask p) j⟩) := by
  simp [roundPerm, Equiv.sigmaCongrRight]

theorem roundPerm_twice (r : Round) (mask : P → Bool) (i : Fin n) :
    A.roundPerm r mask (A.roundPerm r mask i) = i := by
  obtain ⟨s, rfl⟩ := A.slot.surjective i
  rcases s with c | ⟨p, j⟩ <;> simp [Path.switch_twice]

theorem roundPerm_xor (r : Round) (u v : P → Bool) :
    A.roundPerm r (fun p ↦ u p ^^ v p) = A.roundPerm r u * A.roundPerm r v := by
  ext i
  obtain ⟨s, rfl⟩ := A.slot.surjective i
  rcases s with c | ⟨p, j⟩ <;> simp [Equiv.Perm.mul_apply, Path.switch_xor]

/-- Apply the digit-two round to the upper word, then the digit-one round. -/
def switched (one two : P → Bool) : Word n :=
  rotate (A.roundPerm .one one) (rotate (A.roundPerm .two two) y)

theorem le_switched (one two : P → Bool) : x ≤ A.switched one two := by
  intro i
  obtain ⟨s, rfl⟩ := A.slot.surjective i
  rcases s with c | ⟨p, j⟩
  · simpa [switched, rotate] using (A.stationary c).le
  · simpa [switched, rotate, A.lower, A.upper, Path.switched] using
      (A.path p).lower_le_switched (one p) (two p) j

/-- Count only omissions of transpositions actually present in this round. -/
def omissions [Fintype P] (r : Round) (mask : P → Bool) : ℕ :=
  ∑ p, (A.path p).omission r (mask p)

theorem omissions_eq_card [Fintype P] (r : Round) (mask : P → Bool) :
    A.omissions r mask = (univ.filter fun p ↦ (A.path p).hasSite r && !(mask p)).card := by
  simp only [omissions, Path.omission, card_filter]

/-- At most one transposition per path takes part in a fixed digit round. -/
def sites [Fintype P] (r : Round) : Finset P :=
  univ.filter fun p ↦ (A.path p).hasSite r

theorem card_sites_le [Fintype P] (r : Round) : (A.sites r).card ≤ Fintype.card P :=
  card_le_univ _

theorem omissions_le [Fintype P] (r : Round) (mask : P → Bool) :
    A.omissions r mask ≤ (univ.filter fun p ↦ mask p = false).card := by
  rw [A.omissions_eq_card]
  apply card_le_card
  intro p hp
  have h := (mem_filter.mp hp).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact mem_filter.mpr ⟨mem_univ _, h.2⟩

@[simp] theorem omissions_all [Fintype P] (r : Round) :
    A.omissions r (fun _ ↦ true) = 0 := by simp [A.omissions_eq_card]

/-- The global Hamming distance is exactly the number of paths plus the
number of omitted transpositions in the two rounds. -/
theorem switched_distance [Fintype P] [Fintype C] (one two : P → Bool) :
    hammingDistance x (A.switched one two) =
      Fintype.card P + A.omissions .one one + A.omissions .two two := by
  let f (i : Fin n) := if x i ≠ A.switched one two i then 1 else 0
  have hc (c : C) : f (A.slot (.inl c)) = 0 := by
    simp [f, switched, rotate, A.stationary]
  have hp (p : P) (j : Fin (A.path p).length) : f (A.slot (.inr ⟨p, j⟩)) =
      if (A.path p).lower j ≠ (A.path p).switched (one p) (two p) j then 1 else 0 := by
    change (if x _ ≠ y (A.roundPerm .two two (A.roundPerm .one one _)) then 1 else 0) = _
    rw [A.lower, A.roundPerm_slot, A.roundPerm_slot, A.upper]
    rfl
  rw [hammingDistance, differingCoordinates, card_filter]
  change ∑ i, f i = _
  rw [← A.slot.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [hc, hp, sum_const_zero, zero_add, Path.changes, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one, Nat.cast_id, omissions]

/-- Switching every internal vertex leaves one changing coordinate per path. -/
theorem full_distance [Fintype P] [Fintype C] :
    hammingDistance x (A.switched (fun _ ↦ true) (fun _ ↦ true)) = Fintype.card P := by
  simp [A.switched_distance]

include A in
theorem nonempty_of_ne (hne : x ≠ y) : Nonempty P := by
  by_contra h
  apply hne
  funext i
  obtain ⟨s, rfl⟩ := A.slot.surjective i
  rcases s with c | ⟨p, j⟩
  · exact A.stationary c
  · exact (h ⟨p⟩).elim

/-- The involution in round one transports the switched upper word to the
upper member of the mixed pair, with the same outside permutation on both. -/
theorem rotate_switched (π : Perm n) (one two : P → Bool) :
    rotate (A.roundPerm .one one * π) (A.switched one two) =
      rotate (A.roundPerm .two two * π) y := by
  funext i
  change y (A.roundPerm .two two (A.roundPerm .one one (A.roundPerm .one one (π i)))) =
    y (A.roundPerm .two two (π i))
  rw [A.roundPerm_twice]

theorem mixed_le (π : Perm n) (one two : P → Bool) :
    rotate (A.roundPerm .one one * π) x ≤ rotate (A.roundPerm .two two * π) y := by
  rw [← A.rotate_switched π one two]
  exact fun i ↦ A.le_switched one two ((A.roundPerm .one one * π) i)

theorem mixed_distance [Fintype P] [Fintype C] (π : Perm n) (one two : P → Bool) :
    hammingDistance (rotate (A.roundPerm .one one * π) x) (rotate (A.roundPerm .two two * π) y) =
      Fintype.card P + A.omissions .one one + A.omissions .two two := by
  rw [← A.rotate_switched π one two, rotate_distance, A.switched_distance]

/-- Near-full masks in both rounds produce a forbidden mixed pair whenever
the number of paths and the two omission counts fit within the separation. -/
theorem mixed_conflict [Fintype P] [Fintype C] {B : Set (Word n)} {k : ℕ}
    (sep : KSeparated B k) (hne : x ≠ y) (π : Perm n) (one two : P → Bool)
    (budget : Fintype.card P + A.omissions .one one + A.omissions .two two ≤ k)
    (hx : rotate (A.roundPerm .one one * π) x ∈ B)
    (hy : rotate (A.roundPerm .two two * π) y ∈ B) : False := by
  have pos := Fintype.card_pos_iff.mpr (A.nonempty_of_ne hne)
  have hd := A.mixed_distance π one two
  have ne : rotate (A.roundPerm .one one * π) x ≠ rotate (A.roundPerm .two two * π) y := by
    intro he
    rw [he] at hd
    simp [hammingDistance, differingCoordinates] at hd
    omega
  have far := sep hx hy (A.mixed_le π one two) ne
  omega

end Arrangement

end WeightedChains.DThree.PathSwitching
