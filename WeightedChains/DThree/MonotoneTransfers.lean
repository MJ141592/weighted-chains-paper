import WeightedChains.DThree.HighDigits

/-!
# Monotone transfers between rank residues

On phase `b` a word of rank `b + (3k+1)j` has sheet `j` and height
`U - kj`, where `U` is its number of high bits. A profile chooses a phase
offset at each sheet and height. Every such choice that increases weakly
with sheet and decreases weakly with height gives a separated family.
-/

namespace WeightedChains.DThree.MonotoneTransfers

open WeightedChains.Cube Finset
open WeightedChains.DThree.Eventual (Word Phase phase)
open WeightedChains.DThree.HighDigits (high high_le_add_distance)

variable {n k D : ℕ}

/-- The sheet of a word on the integer phase representative `b`. -/
def sheet (k : ℕ) (b : ℤ) (x : Word n) : ℤ :=
  ((rank x : ℤ) - b) / (3 * k + 1 : ℕ)

/-- The high-bit count relative to sheet `j`. -/
def height (k : ℕ) (j : ℤ) (x : Word n) : ℤ := (high x : ℤ) - k * j

/-- A choice among the offsets `0,…,D` at every integer sheet and height. -/
structure Profile (D : ℕ) where
  offset : ℤ → ℤ → Fin (D + 1)
  mono_sheet : ∀ h, Monotone (fun j ↦ offset j h)
  anti_height : ∀ j, Antitone (offset j)

/-- The words on a phase whose offset the profile selects at their cell. -/
def family (n k : ℕ) (s : ℤ) (p : Profile D) : Finset (Word n) :=
  univ.filter fun x ↦ ∃ i : Fin (D + 1),
    phase k x = ((s + i.val : ℤ) : Phase k) ∧
      let j := sheet k (s + i.val) x
      p.offset j (height k j x) = i

/-- A constant profile selects exactly the corresponding rank residue. -/
def Profile.const (i : Fin (D + 1)) : Profile D where
  offset := fun _ _ ↦ i
  mono_sheet := fun _ ↦ monotone_const
  anti_height := fun _ ↦ antitone_const

@[simp] theorem family_const (n k : ℕ) (s : ℤ) (i : Fin (D + 1)) :
    family n k s (Profile.const i) = Eventual.family n k ((s + i.val : ℤ) : Phase k) := by
  ext x
  simp [family, Profile.const]

/-- Membership written directly in the integer sheet coordinate. -/
theorem mem_family_iff {s : ℤ} {p : Profile D} {x : Word n} :
    x ∈ family n k s p ↔ ∃ j : ℤ,
      (rank x : ℤ) = s + (p.offset j (height k j x)).val + (3 * k + 1 : ℕ) * j := by
  simp only [family, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hphase, hi⟩
    refine ⟨sheet k (s + i.val) x, ?_⟩
    rw [hi]
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (s + i.val) (rank x) (3*k+1)).mp
      (by simpa [phase] using hphase.symm)
    rw [sheet, Int.mul_ediv_cancel_of_dvd hdvd]
    ring
  · rintro ⟨j, hr⟩
    let i := p.offset j (height k j x)
    have hmul : (rank x : ℤ) - (s + i.val) = (3 * k + 1 : ℕ) * j := by
      change (rank x : ℤ) = s + i.val + (3 * k + 1 : ℕ) * j at hr
      omega
    refine ⟨i, ?_, ?_⟩
    · have he := (ZMod.intCast_eq_intCast_iff_dvd_sub (s + i.val) (rank x) (3*k+1)).mpr
        ⟨j, hmul⟩
      simpa [phase] using he.symm
    · have hj : sheet k (s + i.val) x = j :=
        Int.ediv_eq_of_eq_mul_right (by positivity) hmul
      simp only [hj, i]

private theorem mul_sheet_step {a b : ℤ} (h : a < b) (c : ℤ) (hc : 0 ≤ c) :
    c * a + c ≤ c * b := by
  simpa only [mul_add, mul_one] using
    mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) hc

/-- Every monotone transfer on an arc shorter than one period is separated,
in every dimension and for every integer starting phase. -/
theorem family_separated (s : ℤ) (p : Profile D) (hD : D < 3 * k + 1) :
    KSeparated (family n k s p : Set (Word n)) k := by
  intro x y hx hy ordered ne
  by_contra! near
  obtain ⟨a, ha⟩ := mem_family_iff.mp hx
  obtain ⟨b, hb⟩ := mem_family_iff.mp hy
  have strict := rank_strictMono ordered ne
  have gap := rank_sub_le_hammingDistance_mul x y ordered
  rcases lt_trichotomy a b with later | same | earlier
  · have hu := high_le_add_distance x y
    have hshift := mul_sheet_step later (k : ℤ) (by positivity)
    have hh : height k b y ≤ height k a x := by unfold height; omega
    have offsets : (p.offset a (height k a x)).val ≤ (p.offset b (height k b y)).val :=
      ((p.mono_sheet _ later.le).trans (p.anti_height b hh))
    have hm := mul_sheet_step later (3 * k + 1 : ℕ) (by positivity)
    omega
  · subst b
    have hu : high x ≤ high y :=
      sum_le_sum fun t _ ↦ Nat.div_le_div_right (show (x t).val ≤ (y t).val from ordered t)
    have hh : height k a x ≤ height k a y := by unfold height; omega
    have offsets : (p.offset a (height k a y)).val ≤ (p.offset a (height k a x)).val :=
      p.anti_height a hh
    omega
  · have hm := mul_sheet_step earlier (3 * k + 1 : ℕ) (by positivity)
    have bound := (p.offset b (height k b y)).isLt
    omega

end WeightedChains.DThree.MonotoneTransfers
