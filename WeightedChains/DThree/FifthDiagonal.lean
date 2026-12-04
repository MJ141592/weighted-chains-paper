import WeightedChains.DThree.Diagonal.Ranks
import Mathlib.Algebra.Order.Rearrangement

/-! Quantitative rearrangement on the two-chain grids used on the fifth diagonal. -/

namespace WeightedChains.DThree.FifthDiagonal

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Diagonal Finset
noncomputable section

private theorem sum_injected {A I : Type*} [Fintype A] [Fintype I]
    (r : A → I) (inj : Function.Injective r) (f : I → ℝ) (pos : ∀ i, 0 ≤ f i) :
    ∑ x, f (r x) ≤ ∑ i, f i := by
  classical
  calc
    _ = ∑ i ∈ univ.image r, f i := (sum_image (fun _ _ _ _ h ↦ inj h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ pos i)

/-- The rearrangement bound still holds when some rows or columns are unused. -/
theorem matching_bound {A I : Type*} [Fintype A] [Fintype I] (r s : A → I)
    (ir : Function.Injective r) (is : Function.Injective s) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (aligned : Monovary a b) :
    ∑ x, a (r x) * b (s x) ≤ ∑ i, a i * b i := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair r s ir is
  simp_rw [← hπ]
  exact (sum_injected r ir (fun i ↦ a i * b (π i))
    (fun i ↦ mul_nonneg (ha i) (hb _))).trans aligned.sum_mul_comp_perm_le_sum_mul

/-- A distinguished row missing all columns above the threshold `v` costs the product
of its own weight gap and the column weight gap. This also holds for an unused row. -/
theorem matching_deficit {A I : Type*} [Fintype A] [Fintype I] (r s : A → I)
    (ir : Function.Injective r) (is : Function.Injective s) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (aligned : Monovary a b)
    (top : I) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (peak : u ≤ a top)
    (other : ∀ i, i ≠ top → a i ≤ u) (miss : ∀ x, r x = top → b (s x) ≤ v) :
    (∑ x, a (r x) * b (s x)) + (a top - u) * (b top - v) ≤ ∑ i, a i * b i := by
  classical
  let extra (i : I) : ℝ := if i = top then a top - u else 0
  have extra_pos (i : I) : 0 ≤ extra i := by
    unfold extra
    split <;> linarith
  have decomp (i : I) : a i = min (a i) u + extra i := by
    by_cases h : i = top
    · subst i
      simp [extra, min_eq_right peak]
    · simp [extra, h, min_eq_left (other i h)]
  have expand (i j : I) : a i * b j = min (a i) u * b j + extra i * b j := by
    rw [← add_mul, ← decomp]
  have base := matching_bound r s ir is (fun i ↦ min (a i) u) b
    (fun i ↦ le_min (ha i) hu) hb (fun _ _ h ↦ min_le_min_right _ (aligned h))
  have residual : (∑ x, extra (r x) * b (s x)) ≤ (a top - u) * v := by
    calc
      _ ≤ ∑ x, extra (r x) * v := by
        apply sum_le_sum
        intro x _
        by_cases h : r x = top
        · exact mul_le_mul_of_nonneg_left (miss x h) (extra_pos _)
        · simp [extra, h]
      _ ≤ ∑ i, extra i * v :=
        sum_injected r ir (fun i ↦ extra i * v) fun i ↦ mul_nonneg (extra_pos _) hv
      _ = _ := by simp [extra, ite_mul]
  have diagonal : (∑ i, extra i * b i) = (a top - u) * b top := by simp [extra, ite_mul]
  have selected := sum_congr (s₁ := univ) rfl (fun x _ ↦ expand (r x) (s x))
  have allRows := sum_congr (s₁ := univ) rfl (fun i _ ↦ expand i i)
  rw [sum_add_distrib] at selected
  rw [sum_add_distrib, diagonal] at allRows
  rw [selected, allRows]
  linarith only [base, residual]

private theorem ascending (n : ℕ) {r s : ℤ} (le : r ≤ s) (below : 2*s ≤ 3*(n : ℤ)) :
    size n r ≤ size n s := by
  obtain ⟨j, rfl⟩ := Int.le.dest le
  induction j with
  | zero => simp
  | succ j ih =>
    apply (ih (by omega) (by omega)).trans
    simpa only [Nat.cast_succ, add_assoc] using size_up n (r+j) (by omega)

private theorem folded (n : ℕ) (r : ℤ) : size n r = size n (min r (3*(n : ℤ)-r)) := by
  rcases le_total r (3*(n : ℤ)-r) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, size_symm]

private theorem size_le_of_fold {n : ℕ} {r s : ℤ}
    (le : min r (3*(n : ℤ)-r) ≤ min s (3*(n : ℤ)-s)) : size n r ≤ size n s := by
  rw [folded n r, folded n s]
  exact ascending n le (by omega)

private theorem middle_aligned {e o : ℕ} {c d : ℤ}
    (even : 3*(e : ℤ) = 2*c) (odd : 3*(o : ℤ) = 2*d+1) :
    Monovary (fun i : ℤ ↦ size e (c+i)) (fun i : ℤ ↦ size o (d-i)) := by
  intro i j h
  change size o (d-i) < size o (d-j) at h
  apply size_le_of_fold
  by_contra! bad
  exact h.not_ge (size_le_of_fold (by omega))

private theorem diagonal_le_middle {e o n : ℕ} (split : Blocks e o n) (c d : ℤ) (I : Finset ℤ) :
    ∑ i ∈ I, size e (c+i) * size o (d-i) ≤ size n (c+d) := by
  have convolve : size n (c+d) = ∑ x : Word e, size o (c+d-rank x) := by
    unfold size total
    rw [split.sum_eq]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    simp only [split.rank_eq, Nat.cast_add]
    split_ifs <;> first | rfl | omega
  rw [convolve]
  calc
    _ = ∑ i ∈ I, ∑ x : Word e, if i = (rank x : ℤ)-c then size o (d-i) else 0 := by
      apply sum_congr rfl
      intro i _
      change (∑ x : Word e, if (rank x : ℤ) = c+i then (1 : ℝ) else 0) * _ = _
      rw [sum_mul]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [show ((rank x : ℤ) = c+i) ↔ i = (rank x : ℤ)-c by omega,
        ite_mul, one_mul, zero_mul]
    _ = ∑ x : Word e, ∑ i ∈ I, if i = (rank x : ℤ)-c then size o (d-i) else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [sum_ite_eq', show d-((rank x : ℤ)-c) = c+d-rank x by ring]
      split <;> first | rfl | exact size_nonneg _ _

private theorem rank_matching_estimate {A : Type*} [Fintype A] {e o n : ℕ} (split : Blocks e o n)
    (r s : A → ℤ) (ir : Function.Injective r) (is : Function.Injective s) {c d : ℤ}
    (even : 3*(e : ℤ) = 2*c) (odd : 3*(o : ℤ) = 2*d+1)
    (v : ℝ) (hv : 0 ≤ v) (allowed : ∀ x, r x = c → size o (s x) ≤ v) :
    (∑ x, size e (r x) * size o (s x)) +
      (size e c - size e (c-1)) * (size o d - v) ≤ size n (c+d) := by
  classical
  let I := insert (0 : ℤ) (univ.image (fun x ↦ r x-c) ∪ univ.image (fun x ↦ d-s x))
  let center : I := ⟨0, mem_insert_self ..⟩
  let row (x : A) : I :=
    ⟨r x-c, mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))⟩
  let col (x : A) : I :=
    ⟨d-s x, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ x)))⟩
  let a (i : I) := size e (c+i)
  let b (i : I) := size o (d-i)
  have ri : Function.Injective row := by
    intro x y h
    apply ir
    have eq := congrArg Subtype.val h
    change r x-c = r y-c at eq
    omega
  have si : Function.Injective col := by
    intro x y h
    apply is
    have eq := congrArg Subtype.val h
    change d-s x = d-s y at eq
    omega
  have bound := matching_deficit row col ri si a b (fun _ ↦ size_nonneg ..)
    (fun _ ↦ size_nonneg ..) (fun _ _ h ↦ middle_aligned even odd h) center
    (size e (c-1)) v (size_nonneg ..) hv
    (by change size e (c-1) ≤ size e (c+0); apply size_le_of_fold; omega)
    (by
      intro i ne
      have nz : (i : ℤ) ≠ 0 := fun eq ↦ ne (Subtype.ext eq)
      exact size_le_of_fold (by omega))
    (by
      intro x hx
      have eq := congrArg Subtype.val hx
      change r x-c = 0 at eq
      simpa [b, col] using allowed x (by omega))
  have sum_bound : (∑ i : I, a i * b i) ≤ size n (c+d) := by
    calc
      _ = ∑ i ∈ I, size e (c+i) * size o (d-i) :=
        sum_coe_sort I (fun i ↦ size e (c+i) * size o (d-i))
      _ ≤ _ := diagonal_le_middle split c d I
  simpa [a, b, row, col, center] using bound.trans sum_bound

/-- An even-by-odd rank matching which misses both odd middle columns on the
even middle row loses the product of the two gaps below the middle. -/
theorem rank_matching_deficit {A : Type*} [Fintype A] {e o n : ℕ} (split : Blocks e o n)
    (r s : A → ℤ) (ir : Function.Injective r) (is : Function.Injective s) {c d : ℤ}
    (even : 3*(e : ℤ) = 2*c) (odd : 3*(o : ℤ) = 2*d+1)
    (miss : ∀ x, r x = c → s x ≠ d ∧ s x ≠ d+1) :
    (∑ x, size e (r x) * size o (s x)) +
      (size e c - size e (c-1)) * (size o d - size o (d-1)) ≤ size n (c+d) := by
  apply rank_matching_estimate split r s ir is even odd _ (size_nonneg ..)
  intro x hr
  obtain ⟨lo, hi⟩ := miss x hr
  exact size_le_of_fold (by omega)

/-- Selected cells in a product of two labelled paths. -/
def chainGrid {e o n : ℕ} (split : Blocks e o n) (P : Finset (Word e)) (Q : Finset (Word o))
    (B : Finset (Word n)) : Finset (Word e × Word o) :=
  (P.product Q).filter fun z ↦ split.equiv z ∈ B

private theorem eq_on_test {n m k : ℕ} {B T : Finset (Word n)}
    (sep : KSeparated (B : Set (Word n)) k) (hm : m ≤ k) (test : Test m T)
    {x y : Word n} (xt : x ∈ T) (yt : y ∈ T) (xb : x ∈ B) (yb : y ∈ B) : x = y := by
  have small : KSeparated (B : Set (Word n)) m :=
    fun hx hy hxy ne ↦ hm.trans_lt (sep hx hy hxy ne)
  exact card_le_one.mp (test.card_separated small) x (mem_filter.mpr ⟨xt, xb⟩)
    y (mem_filter.mpr ⟨yt, yb⟩)

/-- Separation gives distinct row ranks and distinct column ranks in every
product of full paths on blocks of at most `k` coordinates. -/
theorem chain_grid_matching {e o n k : ℕ} (split : Blocks e o n) {P : Finset (Word e)}
    {Q : Finset (Word o)} (hp : Test e P) (hq : Test o Q) (he : e ≤ k) (ho : o ≤ k)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    Set.InjOn (fun z : Word e × Word o ↦ rank z.1) (chainGrid split P Q B) ∧
    Set.InjOn (fun z : Word e × Word o ↦ rank z.2) (chainGrid split P Q B) := by
  constructor
  · rintro ⟨u,v⟩ hx ⟨u',v'⟩ hy eq
    obtain ⟨hx, xb⟩ := mem_filter.mp hx
    obtain ⟨hy, yb⟩ := mem_filter.mp hy
    obtain ⟨up, vq⟩ := mem_product.mp hx
    obtain ⟨up', vq'⟩ := mem_product.mp hy
    obtain rfl : u = u' := hp.phase_inj up up' (congrArg (fun t : ℕ ↦ (t : Phase e)) eq)
    apply split.equiv.injective
    exact eq_on_test sep ho (split.right_test u hq)
      (mem_map.mpr ⟨v, vq, rfl⟩) (mem_map.mpr ⟨v', vq', rfl⟩) xb yb
  · rintro ⟨u,v⟩ hx ⟨u',v'⟩ hy eq
    obtain ⟨hx, xb⟩ := mem_filter.mp hx
    obtain ⟨hy, yb⟩ := mem_filter.mp hy
    obtain ⟨up, vq⟩ := mem_product.mp hx
    obtain ⟨up', vq'⟩ := mem_product.mp hy
    obtain rfl : v = v' := hq.phase_inj vq vq' (congrArg (fun t : ℕ ↦ (t : Phase o)) eq)
    apply split.equiv.injective
    exact eq_on_test sep he (split.left_test v hp)
      (mem_map.mpr ⟨u, up, rfl⟩) (mem_map.mpr ⟨u', up', rfl⟩) xb yb

/-- The weighted sum on one actual separated-family grid. Its expectation on
independent rank-uniform full paths counts the family. -/
def gridPayoff {e o n : ℕ} (split : Blocks e o n) (P : Finset (Word e)) (Q : Finset (Word o))
    (B : Finset (Word n)) : ℝ :=
  ∑ z ∈ chainGrid split P Q B, size e (rank z.1) * size o (rank z.2)

private theorem chain_grid_estimate {e o n k : ℕ} (split : Blocks e o n) {P : Finset (Word e)}
    {Q : Finset (Word o)} (hp : Test e P) (hq : Test o Q) (he : e ≤ k) (ho : o ≤ k)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) {c d : ℤ}
    (even : 3*(e : ℤ) = 2*c) (odd : 3*(o : ℤ) = 2*d+1) (v : ℝ) (hv : 0 ≤ v)
    (allowed : ∀ z ∈ chainGrid split P Q B, (rank z.1 : ℤ) = c → size o (rank z.2) ≤ v) :
    gridPayoff split P Q B + (size e c - size e (c-1)) * (size o d - v) ≤ size n (c+d) := by
  let S := chainGrid split P Q B
  obtain ⟨left, right⟩ := chain_grid_matching split hp hq he ho B sep
  have b := rank_matching_estimate split (fun z : S ↦ (rank z.val.1 : ℤ))
    (fun z : S ↦ (rank z.val.2 : ℤ))
    (fun x y h ↦ Subtype.ext (left x.property y.property (Int.ofNat_inj.mp h)))
    (fun x y h ↦ Subtype.ext (right x.property y.property (Int.ofNat_inj.mp h)))
    even odd v hv (fun z ↦ allowed z.val z.property)
  have sum_eq := sum_coe_sort S (fun z ↦ size e (rank z.1) * size o (rank z.2))
  rwa [sum_eq] at b

/-- Each grid is bounded by the ordinary middle rank of the whole cube. -/
theorem chain_grid_bound {e o n k : ℕ} (split : Blocks e o n) {P : Finset (Word e)}
    {Q : Finset (Word o)} (hp : Test e P) (hq : Test o Q) (he : e ≤ k) (ho : o ≤ k)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) {c d : ℤ}
    (even : 3*(e : ℤ) = 2*c) (odd : 3*(o : ℤ) = 2*d+1) :
    gridPayoff split P Q B ≤ size n (c+d) := by
  have b := chain_grid_estimate split hp hq he ho B sep even odd (size o d) (size_nonneg ..)
    (fun _ _ _ ↦ size_le_of_fold (by omega))
  simpa using b

/-- Missing the two odd middle columns in the even middle row costs the product
of the actual adjacent rank gaps in every such grid. -/
theorem chain_grid_deficit {e o n k : ℕ} (split : Blocks e o n) {P : Finset (Word e)}
    {Q : Finset (Word o)} (hp : Test e P) (hq : Test o Q) (he : e ≤ k) (ho : o ≤ k)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) {c d : ℤ}
    (even : 3*(e : ℤ) = 2*c) (odd : 3*(o : ℤ) = 2*d+1)
    (miss : ∀ z ∈ chainGrid split P Q B, (rank z.1 : ℤ) = c →
      (rank z.2 : ℤ) ≠ d ∧ (rank z.2 : ℤ) ≠ d+1) :
    gridPayoff split P Q B + (size e c - size e (c-1)) * (size o d - size o (d-1)) ≤
      size n (c+d) := by
  apply chain_grid_estimate split hp hq he ho B sep even odd _ (size_nonneg ..)
  intro z hz mid
  obtain ⟨lo, hi⟩ := miss z hz mid
  exact size_le_of_fold (by omega)

/-- A finite probability distribution on full paths which visits every word
with probability equal to the reciprocal of its rank size. -/
structure RankUniformPaths (m : ℕ) (I : Type*) [Fintype I] where
  path : I → Finset (Word m)
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  unit : ∑ i, weight i = 1
  full : ∀ i, Test m (path i)
  uniform : ∀ x : Word m, (∑ i, if x ∈ path i then weight i * size m (rank x) else 0) = 1

/-- Double counting with independent rank-uniform paths recovers the exact
cardinality of a labelled family from its grid payoffs. -/
theorem average_grid_payoff {I J : Type*} [Fintype I] [Fintype J] {e o n : ℕ}
    (split : Blocks e o n) (E : RankUniformPaths e I) (O : RankUniformPaths o J)
    (B : Finset (Word n)) :
    ∑ g : I × J, E.weight g.1 * O.weight g.2 * gridPayoff split (E.path g.1) (O.path g.2) B =
      (B.card : ℝ) := by
  classical
  let a (i : I) (x : Word e) := if x ∈ E.path i then E.weight i * size e (rank x) else 0
  let b (j : J) (y : Word o) := if y ∈ O.path j then O.weight j * size o (rank y) else 0
  let term (g : I × J) (z : Word e × Word o) :=
    if split.equiv z ∈ B then a g.1 z.1 * b g.2 z.2 else 0
  have marked (S : Finset (Word e × Word o)) (f : Word e × Word o → ℝ) :
      ∑ z ∈ S, f z = ∑ z, if z ∈ S then f z else 0 := (sum_ite_mem_eq S f).symm
  have grid (g : I × J) : E.weight g.1 * O.weight g.2 *
      gridPayoff split (E.path g.1) (O.path g.2) B = ∑ z, term g z := by
    rw [gridPayoff, mul_sum, marked]
    apply sum_congr rfl
    intro z _
    by_cases row : z.1 ∈ E.path g.1 <;> by_cases col : z.2 ∈ O.path g.2 <;>
      by_cases member : split.equiv z ∈ B <;>
      simp [chainGrid, term, a, b, row, col, member, mul_left_comm, mul_assoc, mul_comm]
  have cell (z : Word e × Word o) :
      (∑ g : I × J, term g z) = if split.equiv z ∈ B then 1 else 0 := by
    by_cases h : split.equiv z ∈ B
    · simp only [term, if_pos h, Fintype.sum_prod_type]
      rw [← Fintype.sum_mul_sum, E.uniform, O.uniform, one_mul]
    · simp [term, h]
  calc
    _ = ∑ g : I × J, ∑ z, term g z := sum_congr rfl fun g _ ↦ grid g
    _ = ∑ z, ∑ g : I × J, term g z := sum_comm
    _ = ∑ z, if split.equiv z ∈ B then (1 : ℝ) else 0 := sum_congr rfl fun z _ ↦ cell z
    _ = _ := by
      rw [split.equiv.sum_comp (fun x ↦ if x ∈ B then (1 : ℝ) else 0)]
      simp

/-- The probability of any collection of grids missing the specified middle
cells gives a lower bound for the cardinality deficit of the whole family. -/
theorem averaged_grid_deficit {I J : Type*} [Fintype I] [Fintype J] {e o n k : ℕ}
    (split : Blocks e o n) (E : RankUniformPaths e I) (O : RankUniformPaths o J)
    (he : e ≤ k) (ho : o ≤ k) (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    {c d : ℤ} (even : 3*(e : ℤ) = 2*c) (odd : 3*(o : ℤ) = 2*d+1) (bad : Finset (I × J))
    (miss : ∀ g ∈ bad, ∀ z ∈ chainGrid split (E.path g.1) (O.path g.2) B, (rank z.1 : ℤ) = c →
      (rank z.2 : ℤ) ≠ d ∧ (rank z.2 : ℤ) ≠ d+1) :
    (B.card : ℝ) + (∑ g ∈ bad, E.weight g.1 * O.weight g.2) *
      ((size e c - size e (c-1)) * (size o d - size o (d-1))) ≤ size n (c+d) := by
  classical
  let gap := (size e c - size e (c-1)) * (size o d - size o (d-1))
  let mass (g : I × J) := E.weight g.1 * O.weight g.2
  have point (g : I × J) :
      mass g * gridPayoff split (E.path g.1) (O.path g.2) B +
        (if g ∈ bad then mass g else 0) * gap ≤ mass g * size n (c+d) := by
    have pos : 0 ≤ mass g := mul_nonneg (E.nonneg _) (O.nonneg _)
    by_cases h : g ∈ bad
    · rw [if_pos h, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (chain_grid_deficit split (E.full _) (O.full _) he ho B sep even odd (miss g h)) pos
    · rw [if_neg h, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left
        (chain_grid_bound split (E.full _) (O.full _) he ho B sep even odd) pos
  have unit : (∑ g : I × J, mass g) = 1 := by
    simp only [mass, Fintype.sum_prod_type]
    rw [← Fintype.sum_mul_sum, E.unit, O.unit, one_mul]
  have mass_bad := sum_ite_mem_eq bad mass
  have average := sum_le_sum (s := univ) (fun g _ ↦ point g)
  rw [sum_add_distrib, average_grid_payoff, ← sum_mul, mass_bad, ← sum_mul, unit, one_mul] at average
  exact average

end
end WeightedChains.DThree.FifthDiagonal
