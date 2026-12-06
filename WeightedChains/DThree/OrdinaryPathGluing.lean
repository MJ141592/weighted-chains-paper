import WeightedChains.DThree.FiveResidueClock

/-! Gluing the residual integer transports after removing reset paths.
Each unit of an edge flow has a row index. Equal vertex marginals give
bijections of row indices at an intermediate layer. -/

namespace WeightedChains.DThree.OrdinaryPathGluing

open WeightedChains.Cube WeightedChains.DThree.Eventual
open WeightedChains.DThree.TriangleCoupling

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Integer multiplicity of an endpoint in an edge table. -/
def count (f : ι → α) (x : α) : ℕ := Fintype.card {i // f i = x}

private theorem align (f g : ι → α) (same : ∀ x, count f x = count g x) :
    ∃ e : Equiv.Perm ι, ∀ i, g (e i) = f i := by
  classical
  let fibers (x : α) : {i // f i = x} ≃ {i // g i = x} :=
    Fintype.equivOfCardEq (same x)
  exact ⟨Equiv.ofFiberEquiv fibers, Equiv.ofFiberEquiv_map fibers⟩

/-- Each consecutive pair of the resulting paths is the original edge
table up to a permutation of rows. In particular the gluing preserves the
entire pair laws, including their multiplicities. -/
theorem glue {d : ℕ} (left right : ℕ → ι → α)
    (balanced : ∀ j, j+1 < d → ∀ x, count (right j) x = count (left (j+1)) x) :
    ∃ (path : ℕ → ι → α) (row : ℕ → Equiv.Perm ι), ∀ j < d, ∀ i,
      path j i = left j (row j i) ∧ path (j+1) i = right j (row j i) := by
  classical
  have link (j : ℕ) : ∃ e : Equiv.Perm ι, j+1 < d → ∀ i,
      left (j+1) (e i) = right j i := by
    by_cases h : j+1 < d
    · obtain ⟨e, he⟩ := align _ _ (balanced j h)
      exact ⟨e, fun _ ↦ he⟩
    · exact ⟨Equiv.refl _, fun h' ↦ (h h').elim⟩
  choose e he using link
  let row : ℕ → Equiv.Perm ι := Nat.rec (Equiv.refl ι) (fun j prev ↦ prev.trans (e j))
  let path : ℕ → ι → α
    | 0 => left 0
    | j+1 => fun i ↦ right j (row j i)
  refine ⟨path, row, ?_⟩
  intro j hj i
  refine ⟨?_, rfl⟩
  cases j with
  | zero => rfl
  | succ j => exact (he j hj (row j i)).symm

/-- Ordinary steps form a conflict clique throughout any window of at most
`k` steps. The row permutations match each path step to its given table. -/
theorem glue_ordinary {n d k : ℕ} (short : d ≤ k) (left right : ℕ → ι → Word n)
    (balanced : ∀ j, j+1 < d → ∀ x, count (right j) x = count (left (j+1)) x)
    (step : ∀ j < d, ∀ i, left j i ≤ right j i ∧ rank (right j i) = rank (left j i)+1) :
    ∃ (path : ℕ → ι → Word n) (row : ℕ → Equiv.Perm ι),
      (∀ j < d, ∀ i, path j i = left j (row j i) ∧ path (j+1) i = right j (row j i)) ∧
      ∀ i a b, a < b → b ≤ d → WordConflict k (path a i) (path b i) := by
  obtain ⟨path, row, edges⟩ := glue left right balanced
  refine ⟨path, row, edges, ?_⟩
  have segment (i : ι) (a g : ℕ) (hg : a+g ≤ d) :
      path a i ≤ path (a+g) i ∧ rank (path (a+g) i) = rank (path a i)+g := by
    induction g with
    | zero => simp
    | succ g ih =>
      obtain ⟨order, value⟩ := ih (by omega)
      have hj : a+g < d := by omega
      obtain ⟨l, r⟩ := edges (a+g) hj i
      obtain ⟨one, inc⟩ := step (a+g) hj (row (a+g) i)
      rw [← l, ← r] at one inc
      exact ⟨order.trans one, by simpa [value, Nat.add_assoc] using inc⟩
  intro i a b ab bd
  obtain ⟨order, value⟩ := segment i a (b-a) (by omega)
  rw [Nat.add_sub_of_le ab.le] at order value
  refine ⟨fun eq ↦ ?_, Or.inl order, ?_⟩
  · rw [eq] at value
    omega
  · have near := DThree.distance_le_rank_sub order
    omega

end WeightedChains.DThree.OrdinaryPathGluing
