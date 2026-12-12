import WeightedChains.DThree.ScheduledMeasure

/-!
# Testing directions on tight cuts

All cut constraints are affine in the prescribed marginals, and there
are finitely many. For a signed change preserving all the layer totals,
only tight cuts matter. The two signs can use different magnitudes.
-/
namespace WeightedChains.DThree.BandTransport.Schedule
open WeightedChains.Cube Eventual Finset RealTransport SquareCover Filter Topology
noncomputable section
variable {n k D : ℕ} {α τ : Type} [Fintype α] [Fintype τ] [DecidableEq α]
variable {Z : Schedule n k D α τ} {μ : ℕ → α → ℝ}

theorem CutsFor.nonneg (cuts : Z.CutsFor μ) (pos : 0 < D) : ∀ j ≤ D, 0 ≤ μ j := by
  obtain ⟨F,h⟩ := Z.solve cuts
  have nn (j) (hj : j < D) : 0 ≤ F j := (Z.floor_nn j).trans (h j hj).1.1
  intro j hj a
  cases j with
  | zero =>
    rw [←(h 0 pos).2.1]
    exact sum_nonneg fun _ _ ↦ nn 0 pos _ _
  | succ j =>
    rw [←(h j hj).2.2]
    exact sum_nonneg fun _ _ ↦ nn j hj _ _

def slack (Z : Schedule n k D α τ) (μ : ℕ → α → ℝ) (j : ℕ) (U V : Finset α) :=
  (∑ b ∈ V, (μ (j+1) - col (Z.floor j)) b) +
    (∑ a ∈ U, ∑ b ∈ Vᶜ, (Z.cap j - Z.floor j) a b) -
      ∑ a ∈ U, (μ j - row (Z.floor j)) a

structure Tangent (Z : Schedule n k D α τ) (μ v : ℕ → α → ℝ) : Prop where
  zero : ∀ j ≤ D, ∑ a, v j a = 0
  tight : ∀ j < D, ∀ U V, Z.slack μ j U V = 0 → ∑ a ∈ U, v j a = ∑ b ∈ V, v (j+1) b

def shifted (μ v : ℕ → α → ℝ) (t : ℝ) (j : ℕ) (a : α) := μ j a + t * v j a

omit [DecidableEq α] [Fintype τ] in
theorem load_shift (Z : Schedule n k D α τ) (μ v : ℕ → α → ℝ) (t : ℝ) (x : Word n) :
    Z.load (shifted μ v t) x = Z.load μ x + t * Z.load v x := by
  simp only [load,shifted,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem Tangent.small {v} (dir : Z.Tangent μ v) (cuts : Z.CutsFor μ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Z.CutsFor (shifted μ v t) := by
  have each (i : Fin D) (U V : Finset α) :
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ Z.slack (shifted μ v t) i.val U V := by
    let j := i.val
    let L := ∑ a ∈ U, v j a
    let R := ∑ b ∈ V, v (j+1) b
    have law (t : ℝ) :
        Z.slack (shifted μ v t) j U V = Z.slack μ j U V + t * (R-L) := by
      simp only [slack,shifted,Pi.sub_apply,sum_sub_distrib,sum_add_distrib,←mul_sum,R,L]
      ring
    have nn : 0 ≤ Z.slack μ j U V := sub_nonneg.mpr (cuts.cuts j i.isLt U V)
    rcases nn.eq_or_lt with eq|lt
    · have e : L = R := dir.tight _ i.isLt _ _ eq.symm
      exact Eventually.of_forall fun t ↦ by rw [law,e,sub_self,mul_zero,add_zero]; exact nn
    · have h : ContinuousAt (fun t : ℝ ↦ Z.slack μ j U V + t * (R-L)) 0 := by fun_prop
      filter_upwards [continuousAt_const.eventually_lt h
        (show (0:ℝ) < Z.slack μ j U V + 0 * (R-L) by simpa)] with t ht
      rw [law]
      exact le_of_lt ht
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i : Fin D, ∀ U V : Finset α,
      0 ≤ Z.slack (shifted μ v t) i.val U V := by
    simp only [eventually_all]
    exact each
  filter_upwards [all] with t h
  refine ⟨cuts.ordered,fun j hj ↦ ?_,fun j hj U V ↦ sub_nonneg.mp (h ⟨j,hj⟩ U V)⟩
  simp only [shifted,sum_add_distrib,←mul_sum,dir.zero j hj.le,dir.zero (j+1) hj,cuts.balance j hj]

theorem Tangent.vary {v} (dir : Z.Tangent μ v) (cuts : Z.CutsFor μ)
    (hn : 0 < n) (pos : 0 < D) (short : D ≤ k) (ε : ℝ) (ne : ε ≠ 0) :
    ∃ (t : ℝ) (M : Measure n k), 0 < ε*t ∧ M.cost = ∑ a, μ D a ∧
      ∀ x, M.load x = Z.load μ x + t * Z.load v x := by
  have exists_t : ∃ t, 0 < ε*t ∧ Z.CutsFor (shifted μ v t) := by
    rcases lt_or_gt_of_ne ne with h|h
    · obtain ⟨t,lt,c⟩ := ((frequently_lt_nhds (0:ℝ)).and_eventually (dir.small cuts)).exists
      exact ⟨t,mul_pos_of_neg_of_neg h lt,c⟩
    · obtain ⟨t,gt,c⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (dir.small cuts)).exists
      exact ⟨t,mul_pos h gt,c⟩
  obtain ⟨t,ht,c⟩ := exists_t
  obtain ⟨M,price,loads⟩ := Z.measure hn pos short _ (c.nonneg pos) c
  refine ⟨t,M,ht,?_,fun x ↦ ?_⟩
  · simpa only [shifted,sum_add_distrib,←mul_sum,dir.zero D le_rfl,mul_zero,add_zero] using price
  rw [loads,load_shift]

end
end WeightedChains.DThree.BandTransport.Schedule
