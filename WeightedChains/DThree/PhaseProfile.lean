import WeightedChains.DThree.TriangleCoupling

/-!
# Ordered phase profiles and empty columns

The entry `mass i t` is the fraction of phase `i` assigned offset `t`.
Unassigned columns account for the missing row mass. Adjacent switches use
offsets at most `j` in phase `j` and at least `j+1` in phase `j+1`.
-/

namespace WeightedChains.DThree.PhaseProfile

open Finset WeightedChains.Cube WeightedChains.DThree.Eventual
open WeightedChains.DThree.TriangleCoupling (WordConflict)

variable {D : ℕ}

/-- The occupied mass in a row assigned to its own or an earlier phase. -/
def lower (mass : Fin (D + 1) → Fin (D + 1) → ℚ) (i : Fin (D + 1)) : ℚ :=
  ∑ t, if t ≤ i then mass i t else 0

/-- The occupied mass in a row assigned to its own or a later phase. -/
def upper (mass : Fin (D + 1) → Fin (D + 1) → ℚ) (i : Fin (D + 1)) : ℚ :=
  ∑ t, if i ≤ t then mass i t else 0

/-- The occupied mass in a row assigned to a strictly later phase. -/
def later (mass : Fin (D + 1) → Fin (D + 1) → ℚ) (i : Fin (D + 1)) : ℚ :=
  ∑ t, if i < t then mass i t else 0

/-- The mass of the columns without an assigned offset, measured in phase `i`. -/
def hole (mass : Fin (D + 1) → Fin (D + 1) → ℚ) (i : Fin (D + 1)) : ℚ :=
  1 - ∑ t, mass i t

/-- The slack in the adjacent two-phase inequality at the cut after `j`. -/
def deficit (mass : Fin (D + 1) → Fin (D + 1) → ℚ) (j : Fin D) : ℚ :=
  1 - lower mass j.castSucc - upper mass j.succ

private theorem upper_split (mass : Fin (D + 1) → Fin (D + 1) → ℚ) (i : Fin (D + 1)) :
    upper mass i = mass i i + later mass i := by
  calc
    _ = ∑ t, ((if t = i then mass i t else 0) + if i < t then mass i t else 0) := by
      apply sum_congr rfl
      intro t _
      rcases lt_trichotomy t i with h | rfl | h
      · simp [h.ne, h.not_ge, h.not_gt]
      · simp
      · simp [h.ne', h, h.le]
    _ = _ := by simp [sum_add_distrib, later]

private theorem lower_add_later (mass : Fin (D + 1) → Fin (D + 1) → ℚ) (i : Fin (D + 1)) :
    lower mass i + later mass i = ∑ t, mass i t := by
  rw [lower, later, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases h : t ≤ i <;> simp [h, ← not_le]

private theorem upper_zero (mass : Fin (D + 1) → Fin (D + 1) → ℚ) :
    upper mass 0 = 1 - hole mass 0 := by simp [upper, hole]

private theorem later_last (mass : Fin (D + 1) → Fin (D + 1) → ℚ) :
    later mass (Fin.last D) = 0 := by
  exact sum_eq_zero fun i _ ↦ if_neg (not_lt_of_ge (Fin.le_last i))

/-- The selected diagonal is the initial occupied mass plus the changes in
the upper-tail probabilities across all adjacent cuts. -/
theorem diagonal_telescope (mass : Fin (D + 1) → Fin (D + 1) → ℚ) :
    ∑ i, mass i i = (1 - hole mass 0) +
      ∑ j : Fin D, (upper mass j.succ - later mass j.castSucc) := by
  calc
    _ = ∑ i, (upper mass i - later mass i) := by
      apply sum_congr rfl
      intro i _
      rw [upper_split, add_sub_cancel_right]
    _ = _ := by
      rw [sum_sub_distrib, Fin.sum_univ_succ (upper mass),
        Fin.sum_univ_castSucc (later mass), upper_zero, later_last, add_zero, sum_sub_distrib]
      ring

/-- Adjacent dominance on the threshold cuts of a fully assigned profile
bounds the total selected mass. The number of phases may be one. -/
theorem diagonal_le_one (mass : Fin (D + 1) → Fin (D + 1) → ℚ)
    (unit : ∀ i, ∑ t, mass i t = 1)
    (dominance : ∀ j : Fin D, upper mass j.succ ≤ later mass j.castSucc) :
    ∑ i, mass i i ≤ 1 := by
  rw [diagonal_telescope]
  have h := sum_nonpos (s := (univ : Finset (Fin D))) fun j _ ↦ sub_nonpos.mpr (dominance j)
  simpa [hole, unit] using h

/-- Equality in the diagonal bound requires equality at every adjacent cut. -/
theorem diagonal_eq_one_iff (mass : Fin (D + 1) → Fin (D + 1) → ℚ)
    (unit : ∀ i, ∑ t, mass i t = 1)
    (dominance : ∀ j : Fin D, upper mass j.succ ≤ later mass j.castSucc) :
    (∑ i, mass i i) = 1 ↔ ∀ j : Fin D, upper mass j.succ = later mass j.castSucc := by
  rw [diagonal_telescope, show hole mass 0 = 0 by simp [hole, unit], sub_zero, add_eq_left,
    sum_eq_zero_iff_of_nonpos (fun j _ ↦ sub_nonpos.mpr (dominance j))]
  simp [sub_eq_zero]

/-- If each saturated threshold has probability zero or one, equality means
one whole phase was selected and every other phase contributed zero mass. -/
theorem diagonal_rigidity (mass : Fin (D + 1) → Fin (D + 1) → ℚ)
    (nonneg : ∀ i t, 0 ≤ mass i t) (unit : ∀ i, ∑ t, mass i t = 1)
    (dominance : ∀ j : Fin D, upper mass j.succ ≤ later mass j.castSucc)
    (rigid : ∀ j : Fin D, upper mass j.succ = later mass j.castSucc →
      upper mass j.succ = 0 ∨ upper mass j.succ = 1) :
    (∑ i, mass i i) = 1 ↔
      ∃ q, mass q q = 1 ∧ ∀ i, i ≠ q → mass i i = 0 := by
  constructor
  · intro eq
    have sat := (diagonal_eq_one_iff mass unit dominance).mp eq
    have u (i : Fin (D + 1)) : upper mass i = 0 ∨ upper mass i = 1 :=
      Fin.cases (Or.inr (by simp [upper_zero, hole, unit])) (fun j ↦ rigid j (sat j)) i
    have l (i : Fin (D + 1)) : later mass i = 0 ∨ later mass i = 1 :=
      Fin.lastCases (Or.inl (later_last mass)) (fun j ↦ sat j ▸ rigid j (sat j)) i
    have binary (i : Fin (D + 1)) : mass i i = 0 ∨ mass i i = 1 := by
      have pieces := upper_split mass i
      have pos := nonneg i i
      rcases u i with hu | hu <;> rcases l i with hl | hl <;> rw [hu, hl] at pieces <;> grind
    obtain ⟨q, hq⟩ : ∃ q, mass q q = 1 := by
      by_contra! none
      have hz (i) := (binary i).resolve_right (none i)
      simp [hz] at eq
    refine ⟨q, hq, fun i hi ↦ ?_⟩
    have rest := sum_erase_add univ (fun a ↦ mass a a) (mem_univ q)
    rw [eq, hq, add_eq_right] at rest
    exact (sum_eq_zero_iff_of_nonneg (fun a _ ↦ nonneg a a)).mp rest i
      (mem_erase.mpr ⟨hi, mem_univ i⟩)
  · rintro ⟨q, hq, others⟩
    rw [sum_eq_single q (fun i _ hi ↦ others i hi) (by simp), hq]

private theorem cut_change (mass : Fin (D + 1) → Fin (D + 1) → ℚ) (j : Fin D) :
    upper mass j.succ - later mass j.castSucc = hole mass j.castSucc - deficit mass j := by
  unfold hole deficit
  rw [← lower_add_later]
  ring

/-- For at least two phases the exact excess over one is the sum of the
interior hole masses less the sum of the adjacent switch deficits. -/
theorem hole_identity (mass : Fin (D + 2) → Fin (D + 2) → ℚ) :
    ∑ i, mass i i = 1 + (∑ j : Fin D, hole mass j.succ.castSucc)
      - ∑ j : Fin (D + 1), deficit mass j := by
  rw [diagonal_telescope]
  simp_rw [cut_change]
  rw [sum_sub_distrib, Fin.sum_univ_succ (fun j : Fin (D + 1) ↦ hole mass j.castSucc)]
  change (1 - hole mass 0) + (hole mass 0 + _ - _) = _
  ring

section Words

variable {α P : Type*} {n k : ℕ}

/-- Push the uniform measure on each finite side forward by its assigned offset. -/
def fiberMass (A : Fin (D + 1) → Finset α) (v : Fin (D + 1) → α → Fin (D + 1))
    (i t : Fin (D + 1)) : ℚ :=
  (((A i).filter (fun x ↦ v i x = t)).card : ℚ) / (A i).card

private theorem fiberMass_on (A : Fin (D + 1) → Finset α)
    (v : Fin (D + 1) → α → Fin (D + 1)) (i : Fin (D + 1))
    (p : Fin (D + 1) → Prop) [DecidablePred p] :
    (∑ t, if p t then fiberMass A v i t else 0) =
      (((A i).filter (fun x ↦ p (v i x))).card : ℚ) / (A i).card := by
  rw [← sum_filter]
  simp only [fiberMass, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,
    mem_filter, mem_univ, true_and]

private theorem fiberMass_unit (A : Fin (D + 1) → Finset α)
    (v : Fin (D + 1) → α → Fin (D + 1)) (inhabited : ∀ i, (A i).Nonempty) (i) :
    ∑ t, fiberMass A v i t = 1 := by
  have hc := (card_pos.mpr (inhabited i)).ne'
  simpa [hc] using fiberMass_on A v i (fun _ ↦ True)

variable [Preorder P]

/-- Along a conflict from an earlier to a later residue, the index increases weakly. -/
def OrderedOnConflicts (r : Fin (D + 1) → Phase k) (X : Fin (D + 1) → Word n → P) : Prop :=
  ∀ ⦃i j⦄, i < j → ∀ ⦃x⦄, x ∈ family n k (r i) → ∀ ⦃y⦄, y ∈ family n k (r j) →
    WordConflict k x y → X i x ≤ X j y

/-- The labelled words whose assigned offset agrees with their residue index. -/
def selected (r : Fin (D + 1) → Phase k) (X : Fin (D + 1) → Word n → P)
    (p : P → Fin (D + 1)) : Finset (Word n) :=
  univ.biUnion fun i ↦ (family n k (r i)).filter fun x ↦ p (X i x) = i

private theorem conflict_symm {x y : Word n} (h : WordConflict k x y) : WordConflict k y x :=
  ⟨h.1.symm, h.2.1.symm, (hammingDistance_comm x y) ▸ h.2.2⟩

private theorem same_phase {r : Phase k} {x y : Word n}
    (hx : x ∈ family n k r) (hy : y ∈ family n k r) : ¬WordConflict k x y := by
  rintro ⟨ne, le | ge, near⟩
  · exact ne (phase_inj_on_comparable le near ((mem_family.mp hx).trans (mem_family.mp hy).symm))
  · rw [hammingDistance_comm] at near
    exact ne.symm (phase_inj_on_comparable ge near ((mem_family.mp hy).trans (mem_family.mp hx).symm))

/-- Antitone selections on ordered indices are separated on the labelled cube. -/
theorem selected_separated {r : Fin (D + 1) → Phase k} {X : Fin (D + 1) → Word n → P}
    {p : P → Fin (D + 1)} (ordered : OrderedOnConflicts r X) (anti : Antitone p) :
    KSeparated (selected r X p : Set (Word n)) k := by
  intro x y hx hy le ne
  by_contra! near
  have h : WordConflict k x y := ⟨ne, Or.inl le, near⟩
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hy
  obtain ⟨hxi, vxi⟩ := mem_filter.mp hi
  obtain ⟨hyj, vyj⟩ := mem_filter.mp hj
  rcases lt_trichotomy i j with ij | rfl | ji
  · have hle := anti (ordered ij hxi hyj h)
    exact ij.not_ge (vxi ▸ vyj ▸ hle)
  · exact same_phase hxi hyj h
  · have hle := anti (ordered ji hyj hxi (conflict_symm h))
    exact ji.not_ge (vyj ▸ vxi ▸ hle)

/-- The only numerical input needed from the adjacent two-residue theorem. -/
def AdjacentBound (n : ℕ) (r : Fin (D + 1) → Phase k) : Prop :=
  ∀ (j : Fin D) (L R : Finset (Word n)), L ⊆ family n k (r j.castSucc) →
    R ⊆ family n k (r j.succ) → KSeparated (↑(L ∪ R) : Set (Word n)) k →
      (L.card : ℚ) / (family n k (r j.castSucc)).card +
      (R.card : ℚ) / (family n k (r j.succ)).card ≤ 1

private theorem switch_separated {r : Fin (D + 1) → Phase k} {X : Fin (D + 1) → Word n → P}
    {p : P → Fin (D + 1)} (ordered : OrderedOnConflicts r X) (anti : Antitone p) (j : Fin D) :
    KSeparated (↑(((family n k (r j.castSucc)).filter (fun x ↦ p (X j.castSucc x) ≤ j.castSucc)) ∪
      ((family n k (r j.succ)).filter (fun y ↦ j.succ ≤ p (X j.succ y)))) : Set (Word n)) k := by
  intro x y hx hy le ne
  by_contra! near
  have h : WordConflict k x y := ⟨ne, Or.inl le, near⟩
  have cross {u v : Word n} (hu : u ∈ family n k (r j.castSucc))
      (lu : p (X j.castSucc u) ≤ j.castSucc) (hv : v ∈ family n k (r j.succ))
      (rv : j.succ ≤ p (X j.succ v)) (conflict : WordConflict k u v) : False :=
    Fin.castSucc_lt_succ.not_ge (rv.trans ((anti (ordered Fin.castSucc_lt_succ hu hv conflict)).trans lu))
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact same_phase (mem_filter.mp hx).1 (mem_filter.mp hy).1 h
  · exact cross (mem_filter.mp hx).1 (mem_filter.mp hx).2 (mem_filter.mp hy).1 (mem_filter.mp hy).2 h
  · exact cross (mem_filter.mp hy).1 (mem_filter.mp hy).2 (mem_filter.mp hx).1 (mem_filter.mp hx).2
      (conflict_symm h)
  · exact same_phase (mem_filter.mp hx).1 (mem_filter.mp hy).1 h

/-- Ordered profiles satisfy the normalized bound on actual rank residues
whenever the adjacent separated pairs satisfy their normalized bound. -/
theorem normalized_word_profile {r : Fin (D + 1) → Phase k} {X : Fin (D + 1) → Word n → P}
    {p : P → Fin (D + 1)} (ordered : OrderedOnConflicts r X) (anti : Antitone p)
    (inhabited : ∀ i, (family n k (r i)).Nonempty) (adjacent : AdjacentBound n r) :
    (∑ i, (((family n k (r i)).filter (fun x ↦ p (X i x) = i)).card : ℚ) /
      (family n k (r i)).card) ≤ 1 := by
  let A (i) := family n k (r i)
  let v (i) (x : Word n) := p (X i x)
  let mass := fiberMass A v
  have unit := fiberMass_unit A v inhabited
  apply diagonal_le_one mass unit
  intro j
  have bound := adjacent j _ _ (filter_subset _ _) (filter_subset _ _)
    (switch_separated ordered anti j)
  have left := fiberMass_on A v j.castSucc (· ≤ j.castSucc)
  have right := fiberMass_on A v j.succ (j.succ ≤ ·)
  change lower mass j.castSucc = _ at left
  change upper mass j.succ = _ at right
  have complement := lower_add_later mass j.castSucc
  rw [unit] at complement
  change _ + _ ≤ (1 : ℚ) at bound
  rw [← left, ← right] at bound
  linarith

end Words

end WeightedChains.DThree.PhaseProfile
