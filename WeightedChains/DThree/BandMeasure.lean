import WeightedChains.DThree.RealGluing

/-!
# Converting edge tables into the measures used by the square proof

The reserved paths may have extra sites beyond the band. Their loads are
retained exactly and do not increase the cost of the measure.
-/
namespace WeightedChains.DThree.BandTransport
open WeightedChains.Cube Eventual Finset SquareCover
open RelativeOrbit (Clique)
open TriangleCoupling (WordConflict)
noncomputable section
variable {n k D : ℕ} {ι τ : Type} [Fintype ι] [Fintype τ]

private def cliqueRow {S : Finset ℕ} {w : ℕ → Word n} (h : Clique k S w) :
    RelativeOrbit.Row n k where
  sites := S
  peaks := S
  word := w
  sub := Subset.rfl
  clique := h
  error := 0
  slack := 0
  pos := le_rfl
  nonneg := le_rfl
  budget := by simp
  tests i hi j hj ne := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact Or.inl (.direct (h i hi j hj lt))
    · exact Or.inr (.direct (h j hj i hi gt))

private theorem from_cliques (p : ι → ℝ) (S : ι → Finset ℕ) (w : ι → ℕ → Word n)
    (paid : ∀ i, 0 ≤ p i) (clique : ∀ i, 0 < p i → Clique k (S i) (w i)) :
    ∃ M : Measure n k, M.cost = ∑ i, p i ∧
      ∀ x, M.load x = ∑ i, p i * ∑ j ∈ S i, avg {x} (w i j) := by
  let A (i) := if 0 < p i then S i else ∅
  have h (i) : Clique k (A i) (w i) := by
    unfold A
    split
    · exact clique i ‹_›
    · simp [Clique]
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_,fun i ↦ cliqueRow (h (e i)),fun i ↦ p (e i),fun i ↦ paid _⟩,
    e.sum_comp p,fun x ↦ ?_⟩
  rw [←e.sum_comp (fun i ↦ p i * ∑ j ∈ S i, avg {x} (w i j))]
  unfold Measure.load
  apply sum_congr rfl
  intro i _
  by_cases pos : 0 < p (e i)
  · simp [cliqueRow,RelativeOrbit.Row.charge,A,pos]
  · simp [le_antisymm (not_lt.mp pos) (paid _)]

namespace Tables
variable (T : Tables n k D ι τ)
attribute [local instance] Prefix.fin

private theorem path_clique (P : T.Prefix D) (short : D ≤ k)
    (i : P.I) (pos : 0 < P.price i) : Clique k (range (D+1)) (P.path i) := by
  intro a _ b hb lt
  have endpt : b ≤ D := Nat.le_of_lt_succ (mem_range.mp hb)
  have segment (l : ℕ) (fit : a+l ≤ D) :
      P.path i a ≤ P.path i (a+l) ∧ rank (P.path i (a+l)) = rank (P.path i a) + l := by
    induction l with
    | zero => simp
    | succ l ih =>
      obtain ⟨le,e⟩ := ih (by omega)
      obtain ⟨le',e'⟩ := P.ordinary i pos (a+l) (by omega)
      exact ⟨le.trans le',by rw [←Nat.add_assoc,e',e,Nat.add_assoc]⟩
  obtain ⟨le,inc⟩ := segment (b-a) (by omega)
  rw [Nat.add_sub_of_le lt.le] at le inc
  refine ⟨fun h ↦ ?_,Or.inl le,?_⟩
  · rw [h] at inc
    omega
  · have := DThree.distance_le_rank_sub le
    omega

/-- Credit of the extra sites of the reserved paths only. -/
def extraLoad (E : τ → Finset ℕ) (x : Word n) :=
  ∑ t, T.price t * ∑ j ∈ E t, avg {x} (T.path t j)

/-- Real, type-indexed ordinary edge tables are sufficient. All the weights,
including those of paths crossing a reset, are accounted for. -/
theorem to_measure_with_extras (pos : 0 < D) (short : D ≤ k)
    (E : τ → Finset ℕ) (dis : ∀ t, Disjoint (range (D+1)) (E t))
    (full : ∀ t, Clique k (range (D+1) ∪ E t) (T.path t)) :
    ∃ M : Measure n k, M.cost = ∑ x, T.mass D x ∧
      ∀ x, M.load x = (∑ y, T.load y * avg {x} y) + T.extraLoad E x := by
  obtain ⟨P⟩ := T.joined pos
  let R := range (D+1)
  let w : P.I ⊕ τ → ℝ := Sum.elim P.price T.price
  let S : P.I ⊕ τ → Finset ℕ := Sum.elim (fun _ ↦ R) (fun t ↦ R ∪ E t)
  let u : P.I ⊕ τ → ℕ → Word n := Sum.elim P.path T.path
  have paid : ∀ i, 0 ≤ w i := Sum.rec P.paid T.paid
  have good (i) (h : 0 < w i) : Clique k (S i) (u i) := by
    cases i with
    | inl a => exact T.path_clique P short a h
    | inr t => exact full t
  obtain ⟨M,cost,loads⟩ := from_cliques w S u paid good
  refine ⟨M,?_,fun x ↦ ?_⟩
  · have total := P.marginal D le_rfl (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    simp only [residual,mul_one] at total
    rw [cost,Fintype.sum_sum_type]
    simpa only [w,Sum.elim_inl,Sum.elim_inr] using eq_sub_iff_add_eq.mp total
  · have point (j) (hj : j ∈ R) :
        (∑ a, P.price a * avg {x} (P.path a j)) + (∑ t, T.price t * avg {x} (T.path t j)) =
        ∑ y, T.mass j y * avg {x} y :=
      eq_sub_iff_add_eq.mp (P.marginal j (Nat.le_of_lt_succ (mem_range.mp hj)) _ (inv_avg _))
    have sum := sum_congr (s₁ := R) rfl point
    rw [sum_add_distrib,sum_comm,sum_comm (s := R) (t := (univ : Finset τ)),sum_comm
      (s := R) (t := (univ : Finset (Word n)))] at sum
    rw [loads,Fintype.sum_sum_type]
    simp only [w,S,u,Sum.elim_inl,Sum.elim_inr,R,sum_union (dis _),mul_add,sum_add_distrib,
      extraLoad,←add_assoc]
    simp only [←mul_sum,←sum_mul] at sum
    exact congrArg (· + T.extraLoad E x) sum

theorem to_measure (pos : 0 < D) (short : D ≤ k) (symm : Invariant T.load) :
    ∃ M : Measure n k, M.cost = ∑ x, T.mass D x ∧ M.load = T.load := by
  have full (t) : Clique k (range (D+1) ∪ ∅) (T.path t) := by
    rw [union_empty]
    exact fun i _ j hj lt ↦ T.clique t i j lt (Nat.le_of_lt_succ (mem_range.mp hj))
  obtain ⟨M,cost,loads⟩ := T.to_measure_with_extras pos short (fun _ ↦ ∅)
    (fun _ ↦ disjoint_empty_right _) full
  exact ⟨M,cost,funext fun x ↦ by simpa [extraLoad,sum_selected _ symm] using loads x⟩

end Tables
end
end WeightedChains.DThree.BandTransport
