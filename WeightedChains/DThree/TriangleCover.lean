import WeightedChains.DThree.TriangleCoupling

/-! A dominating integer measure on conflict triangles bounds labelled families.
A strict covering weight at any word excludes it from every family attaining
the budget. This allows the three prescribed residue sizes to differ. -/

namespace WeightedChains.DThree.TriangleCover

open Finset WeightedChains.Cube WeightedChains.DThree.Eventual
open WeightedChains.DThree.TriangleCoupling

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Total price of all slots occupied by a vertex. -/
def coverage (T : Table ι α) (x : α) : ℕ := ∑ i, T.marginal i x

/-- All three vertices of every positive row conflict pairwise. -/
def OnTriangles (T : Table ι α) (E : α → α → Prop) : Prop :=
  ∀ t, 0 < T.mass t → ∀ i j, i < j → E (T.vertex t i) (T.vertex t j)

theorem sum_coverage_le (T : Table ι α) {E : α → α → Prop} (rows : OnTriangles T E)
    (B : Finset α) (independent : ∀ x ∈ B, ∀ y ∈ B, ¬ E x y) :
    ∑ x ∈ B, coverage T x ≤ T.total := by
  classical
  have sum_slot (i : Fin 3) :
      ∑ x ∈ B, T.marginal i x = ∑ t, if T.vertex t i ∈ B then T.mass t else 0 := by
    simp only [Table.marginal]
    rw [sum_comm]
    exact sum_congr rfl fun t _ ↦ sum_ite_eq B (T.vertex t i) _
  simp only [coverage, Table.total]
  rw [sum_comm]
  simp_rw [sum_slot]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  by_cases zero : T.mass t = 0
  · simp [zero]
  let hits := (univ : Finset (Fin 3)).filter fun i ↦ T.vertex t i ∈ B
  have clash {i j : Fin 3} (hi : i ∈ hits) (hj : j ∈ hits) (lt : i < j) : False :=
    independent _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
      (rows t (Nat.pos_of_ne_zero zero) i j lt)
  have bound : hits.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (clash hi hj lt).elim
    · exact eq
    · exact (clash hj hi gt).elim
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, one_mul, hits] using
    Nat.mul_le_mul_right (T.mass t) bound

/-- A covered independent family respects the budget. At equality every
selected word has exactly the prescribed minimum incident weight. -/
theorem card_and_tight (T : Table ι α) {E : α → α → Prop} (rows : OnTriangles T E)
    (B : Finset α) (independent : ∀ x ∈ B, ∀ y ∈ B, ¬ E x y)
    {unit budget : ℕ} (pos : 0 < unit) (cost : T.total ≤ budget * unit)
    (covers : ∀ x ∈ B, unit ≤ coverage T x) :
    B.card ≤ budget ∧ (B.card = budget → ∀ x ∈ B, coverage T x = unit) := by
  have spent := (sum_coverage_le T rows B independent).trans cost
  have baseline : ∑ _x ∈ B, unit = B.card * unit := by simp
  constructor
  · have bound := (sum_le_sum covers).trans spent
    rw [baseline] at bound
    exact Nat.le_of_mul_le_mul_right bound pos
  · intro equal x hx
    apply le_antisymm _ (covers x hx)
    by_contra! excess
    have strict := sum_lt_sum covers ⟨x, hx, excess⟩
    rw [baseline, equal] at strict
    exact (strict.trans_le spent).false

/-- A labelled extremizer omits every word covered strictly above the unit.
After omitting one endpoint, the remaining family lies on the other two
residues whenever the given support consists of three residues. -/
theorem word_card_and_exclusion {n k : ℕ} (T : Table ι (Word n))
    (rows : OnTriangles T (WordConflict k)) (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) {unit budget : ℕ} (pos : 0 < unit)
    (cost : T.total ≤ budget * unit) (covers : ∀ x ∈ B, unit ≤ coverage T x)
    (r : Phase k) (excess : ∀ x ∈ family n k r, unit < coverage T x) :
    B.card ≤ budget ∧ (B.card = budget → Disjoint B (family n k r)) := by
  have independent (x : Word n) (hx : x ∈ B) (y : Word n) (hy : y ∈ B) : ¬ WordConflict k x y := by
    rintro ⟨ne, le | ge, near⟩
    · exact near.not_gt (sep hx hy le ne)
    · rw [hammingDistance_comm] at near
      exact near.not_gt (sep hy hx ge ne.symm)
  obtain ⟨bound, tight⟩ := card_and_tight T rows B independent pos cost covers
  refine ⟨bound, fun eq ↦ disjoint_left.mpr ?_⟩
  intro x hx hy
  exact (ne_of_gt (excess x hy)) (tight eq x hx)

end WeightedChains.DThree.TriangleCover
