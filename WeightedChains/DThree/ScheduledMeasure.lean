import WeightedChains.DThree.ResetFloors

/-!
# From cuts with reset floors to priced lists

A solution of the adjacent cut problems determines all reset prices at
once. Subtract the occupied incidences of every reserved path before
gluing. This gives a measure with specified type marginals and the
additional coverage of any fixed-price tail reservations.
-/
namespace WeightedChains.DThree.BandTransport.Schedule
open WeightedChains.Cube Eventual Finset RealTransport SquareCover
noncomputable section
variable {n k D : ℕ} {α τ : Type} [Fintype α] [Fintype τ]
variable (Z : Schedule n k D α τ)

def load (μ : ℕ → α → ℝ) (x : Word n) :=
  ∑ j ∈ range (D+1), ∑ a, μ j a * avg {x} (Z.label j a)

def credit (E : τ → Finset ℕ) (x : Word n) :=
  ∑ t, Z.fixed t * ∑ j ∈ E t, avg {x} (Z.path t j)

private def mass (μ : ℕ → α → ℝ) (j : ℕ) (x : Word n) :=
  ∑ a, if Z.label j a = x then μ j a else 0

omit [Fintype τ] in
private theorem push (μ : ℕ → α → ℝ) (j) (f : Word n → ℝ) :
    ∑ x, Z.mass μ j x * f x = ∑ a, μ j a * f (Z.label j a) := by
  simp only [mass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

private theorem table (hn : 0 < n) (μ : ℕ → α → ℝ) (nn : ∀ j ≤ D, 0 ≤ μ j)
    (F : MatrixFlow α) (edge : ∀ j < D,
      F j ∈ Set.Icc (Z.floor j) (Z.cap j) ∧ row (F j) = μ j ∧ col (F j) = μ (j+1)) :
    ∃ T : Tables n k D (α × α) τ, T.mass = Z.mass μ ∧ T.price = Z.price F ∧ T.path = Z.path := by
  have feasible := fun j hj ↦ (edge j hj).1
  let w (j) (e : α × α) := F j e.1 e.2 - Z.reserved F j e.1 e.2
  have select (j) (e : α × α) : ∃ u v : Word n, u ≤ v ∧ rank v = rank u + 1 ∧
      (j < D → 0 < w j e → typeOf u = typeOf (Z.label j e.1) ∧
        typeOf v = typeOf (Z.label (j+1) e.2)) := by
    by_cases good : j < D ∧ 0 < w j e
    · obtain ⟨hc,hr⟩ := (Z.residual_properties feasible j good.1 e.1 e.2).2 good.2
      obtain ⟨u,v,l,r,h⟩ := Z.ordinary j good.1 _ _ hc hr
      exact ⟨u,v,l,r,fun _ _ ↦ h⟩
    · have low : rank (⊥ : Word n) = 0 := sum_eq_zero fun _ _ ↦ rfl
      have high : rank (⊤ : Word n) = n*3 := by simp [rank,Pi.top_apply]
      obtain ⟨v,l,_,r⟩ := DThree.exists_at_offset (show (⊥ : Word n) ≤ ⊤ from bot_le) 1 (by omega)
      exact ⟨_,v,l,r,fun h p ↦ (good ⟨h,p⟩).elim⟩
  choose src dst h using select
  have paid : ∀ j < D, ∀ e, 0 ≤ w j e := fun j hj e ↦
    (Z.residual_properties feasible j hj e.1 e.2).1
  have step (j) (hj : j < D) (f : Word n → ℝ)
      (p : α × α → Word n) (g : α → α → ℝ)
      (ok : ∀ e, 0 < w j e → f (p e) = g e.1 e.2) :
      ∑ e, w j e * f (p e) =
      (∑ a, ∑ b, F j a b * g a b) - ∑ t, Z.price F t * g (Z.route t j) (Z.route t (j+1)) := by
    rw [←Z.reserved_sum F j g,←sum_sub_distrib,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    rw [←sub_mul]
    by_cases pos : 0 < w j (a,b)
    · rw [ok _ pos]
    · rw [show F j a b - _ = 0 from le_antisymm (not_lt.mp pos) (paid j hj (a,b))]
      simp [le_antisymm (not_lt.mp pos) (paid j hj (a,b))]
  have paths (j) (hj : j ≤ D) (f) (inv : Invariant f) :
      (∑ t, Z.price F t * f (Z.path t j)) =
      ∑ t, Z.price F t * f (Z.label j (Z.route t j)) := by
    exact sum_congr rfl fun t _ ↦ congrArg (Z.price F t * ·) (inv _ _ (Z.same t j hj))
  refine ⟨{
    price := Z.price F, path := Z.path, mass := Z.mass μ
    flow := w, src := src, dst := dst
    paid := Z.price_nn fun j hj ↦ (Z.floor_nn j).trans (feasible j hj).1
    clique := Z.clique, nonneg := paid
    unit := fun j _ e ↦ ⟨(h j e).1,(h j e).2.1⟩
    positive := ?_, left := ?_, right := ?_ },rfl,rfl,rfl⟩
  · intro j hj x
    exact sum_nonneg fun a _ ↦ ite_nonneg (nn j hj a) le_rfl
  · intro j hj f inv
    rw [Z.push,paths j hj.le _ inv,step j hj f (src j) (fun a _ ↦ f (Z.label j a))
      (fun e pos ↦ inv _ _ ((h j e).2.2 hj pos).1),add_sub_cancel,←(edge j hj).2.1]
    simp only [row,sum_mul]
  · intro j hj f inv
    rw [Z.push,paths (j+1) hj _ inv,step j hj f (dst j) (fun _ b ↦ f (Z.label (j+1) b))
      (fun e pos ↦ inv _ _ ((h j e).2.2 hj pos).2),add_sub_cancel,←(edge j hj).2.2]
    simp only [col,sum_mul]
    exact sum_comm

variable [DecidableEq α]

theorem measure_with_extras (hn : 0 < n) (pos : 0 < D) (short : D ≤ k)
    (μ : ℕ → α → ℝ) (nn : ∀ j ≤ D, 0 ≤ μ j) (cuts : Z.CutsFor μ)
    (E : τ → Finset ℕ) (fixed : ∀ t, (E t).Nonempty → Z.pivot t = none)
    (dis : ∀ t, Disjoint (range (D+1)) (E t))
    (clique : ∀ t, RelativeOrbit.Clique k (range (D+1) ∪ E t) (Z.path t)) :
    ∃ M : Measure n k, M.cost = ∑ a, μ D a ∧ ∀ x, M.load x = Z.load μ x + Z.credit E x := by
  obtain ⟨F,hF⟩ := Z.solve cuts
  obtain ⟨T,m,p,q⟩ := Z.table hn μ nn F hF
  obtain ⟨M,c,l⟩ := T.to_measure_with_extras pos short E dis (q.symm ▸ clique)
  refine ⟨M,?_,fun x ↦ ?_⟩
  · rw [c,m]
    simpa only [mul_one] using Z.push μ D (fun _ ↦ 1)
  · rw [l]
    simp only [Tables.load,Tables.extraLoad,p,q,m]
    congr 1
    · simp only [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ ↦ Z.push μ j _
    · apply sum_congr rfl
      intro t _
      rcases (E t).eq_empty_or_nonempty with e|h
      · simp [e]
      · simp [price,fixed t h]

theorem measure (hn : 0 < n) (pos : 0 < D) (short : D ≤ k)
    (μ : ℕ → α → ℝ) (nn : ∀ j ≤ D, 0 ≤ μ j) (cuts : Z.CutsFor μ) :
    ∃ M : Measure n k, M.cost = ∑ a, μ D a ∧ M.load = Z.load μ := by
  have clique (t) : RelativeOrbit.Clique k (range (D+1) ∪ ∅) (Z.path t) := by
    rw [union_empty]
    exact fun i _ j hj lt ↦ Z.clique t i j lt (Nat.le_of_lt_succ (mem_range.mp hj))
  obtain ⟨M,cost,loads⟩ := Z.measure_with_extras hn pos short μ nn cuts (fun _ ↦ ∅)
    (by simp) (fun _ ↦ disjoint_empty_right _) clique
  exact ⟨M,cost,funext fun x ↦ by simpa [credit] using loads x⟩

end
end WeightedChains.DThree.BandTransport.Schedule
