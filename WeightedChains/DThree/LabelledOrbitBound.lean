import WeightedChains.DThree.OrbitMasks
import WeightedChains.DThree.PathRealization

/-! A paired orbit of two words has small simultaneous occupancy when the
paths in its digit-edge decomposition leave room inside the separation. -/

namespace WeightedChains.DThree.LabelledOrbitBound

open WeightedChains.Cube WeightedChains.DThree.Diagonal PathSwitching Finset

def hits {n : ℕ} (B : Finset (Word n)) (x y : Word n) : Finset (Perm n) :=
  univ.filter fun π ↦ rotate π x ∈ B ∧ rotate π y ∈ B

theorem card_hits_of_arrangement {n k s : ℕ} {P C : Type*} [Fintype P] [Fintype C]
    {x y : Word n} (A : Arrangement x y P C) (hne : x ≠ y)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (budget : Fintype.card P + 2*(s-1) ≤ k) :
    (hits B x y).card * s^6 ≤ 30*(Fintype.card P)^3 * Fintype.card (Perm n) := by
  apply OrbitMasks.card_le s _ (A.roundPerm .one) (A.roundPerm .two)
    (A.roundPerm_xor .one) (A.roundPerm_xor .two)
  intro π _ u v hu hv h₁ h₂
  apply A.mixed_conflict sep hne π u v _ (mem_filter.mp h₁).2.1 (mem_filter.mp h₂).2.2
  have h₁ := A.omissions_le .one u
  have h₂ := A.omissions_le .two v
  change (univ.filter fun p ↦ u p = false).card < s at hu
  change (univ.filter fun p ↦ v p = false).card < s at hv
  omega

/-- The positive excess of digit counts equals half their ℓ¹ distance.
For comparable labelled words only this histogram distance enters the bound. -/
def typeDistance {n : ℕ} (x y : Word n) : ℕ :=
  ∑ i, (typeOf x i - typeOf y i)

theorem typeDistance_comm {n : ℕ} (x y : Word n) : typeDistance x y = typeDistance y x := by
  have each (i : Fin 4) : typeOf x i + (typeOf y i - typeOf x i) =
      typeOf y i + (typeOf x i - typeOf y i) := by omega
  have h := sum_congr (s₁ := univ) rfl (fun i _ ↦ each i)
  simp only [sum_add_distrib, sum_typeOf] at h
  exact (Nat.add_left_cancel h).symm

theorem twice_typeDistance {n : ℕ} (x y : Word n) :
    2 * typeDistance x y = ∑ i, Nat.dist (typeOf x i) (typeOf y i) := by
  rw [two_mul, typeDistance_comm x y]
  nth_rw 2 [typeDistance_comm y x]
  simp only [typeDistance, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [Nat.dist, Nat.add_comm]

/-- For every separated family and every ordered, distinct pair, at most
a fraction `30 * d^3 / s^6` of common coordinate permutations put both
words into the family, whenever `d + 2*(s-1) ≤ k`. -/
theorem card_hits {n k s : ℕ} {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    {x y : Word n} (le : x ≤ y) (hne : x ≠ y) (budget : typeDistance x y + 2*(s-1) ≤ k) :
    (hits B x y).card * s^6 ≤ 30*(typeDistance x y)^3 * Fintype.card (Perm n) := by
  have paths : Fintype.card (PathRealization.Paths x y) = typeDistance x y :=
    PathRealization.card_paths le
  simpa only [paths] using
    card_hits_of_arrangement (PathRealization.arrangement le) hne sep (paths.symm ▸ budget)

end WeightedChains.DThree.LabelledOrbitBound
