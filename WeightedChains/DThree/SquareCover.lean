import WeightedChains.DThree.RelativeLimit
import WeightedChains.DThree.BandClassification

/-!
# Combining the three measures in the square argument

The finite data in this file are independent of the family being tested.
The existence argument for these data on large squares is in the manuscript
`notes/extension-research/d3-square-cover.tex`.
-/

namespace WeightedChains.DThree.SquareCover

open WeightedChains.Cube Eventual BandTransport Finset
noncomputable section
variable {n k : ℕ}

/-- A finite weighted collection of lists. Each clique is a special case
of a row. Prices are in units of one labelled word. -/
structure Measure (n k : ℕ) where
  size : ℕ
  row : Fin size → RelativeOrbit.Row n k
  price : Fin size → ℝ
  paid : ∀ i, 0 ≤ price i

def Measure.cost (T : Measure n k) := ∑ i, T.price i

/-- Load at an individual labelled word, after uniformly permuting each row. -/
def Measure.load (T : Measure n k) (x : Word n) :=
  ∑ i, T.price i * (T.row i).charge (avg {x})

theorem singleton_sum (B : Finset (Word n)) (x : Word n) :
    ∑ y ∈ B, avg {y} x = avg B x := by
  classical
  simp only [avg, ←sum_div, Diagonal.orbitSum, Nat.cast_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro π _
  simp [Diagonal.marks]

theorem row_sum (B : Finset (Word n)) (r : RelativeOrbit.Row n k) :
    ∑ y ∈ B, r.charge (avg {y}) = r.charge (avg B) := by
  simp only [RelativeOrbit.Row.charge,sum_add_distrib, ←sum_div]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ singleton_sum B _
  · rw [sum_comm]
    simp only [singleton_sum]

theorem Measure.bound (T : Measure n k) {B : Finset (Word n)}
    (sep : KSeparated (B : Set (Word n)) k) : ∑ x ∈ B, T.load x ≤ T.cost := by
  unfold load cost
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [←mul_sum, row_sum]
  exact mul_le_of_le_one_right (T.paid i) ((T.row i).charge_le_one sep)

/-- The bump in equation (4) is nonnegative, and the corrected marginal
has exactly the prescribed total K. Here p is the physical phase mass,
P is the cost of the lists, g their credited mass and C the width ratio. -/
theorem correction {p P g ρ C K Q a : ℝ} (ratio : 1 ≤ C)
    (cost : K = (1-ρ)*(C*p)-P)
    (loss : P-g ≤ K*(C-1)) (bump : 0 < Q)
    (eq : a*Q = K*(1-1/C)-(P-g)/C) :
    0 ≤ a ∧ (1-ρ)*p-g/C+a*Q = K := by
  have pos : 0 < C := by linarith
  have id : a*Q*C = K*(C-1)-(P-g) := by rw [eq]; field_simp
  constructor
  · apply (mul_nonneg_iff_of_pos_right bump).mp
    apply (mul_nonneg_iff_of_pos_right pos).mp
    linarith
  · apply (mul_left_injective₀ pos.ne')
    dsimp only
    rw [add_mul, sub_mul, div_mul_cancel₀ _ pos.ne', id]
    linarith only [cost]

/-- The three pointwise coverage checks. On the inner band the exact
correction absorbs the Gaussian error. Outside it the improvement is strict. -/
theorem combine {g s l ρ C : ℝ} {inner intermediate bulk : Prop}
    (nonneg : 0 ≤ g ∧ 0 ≤ s ∧ 0 ≤ l)
    (inside : inner → 1 ≤ C ∧ 1-ρ-g/C ≤ s ∧ ρ ≤ l)
    (gaussian : ¬inner → bulk → 1 < g)
    (long : ¬inner → intermediate → ¬bulk → 2 ≤ l)
    (reserved : ¬intermediate → ¬bulk → 2 ≤ s) :
    1 ≤ g+s+l ∧ (g+s+l ≤ 1 → inner) := by
  by_cases hi : inner
  · obtain ⟨ratio,hs,hl⟩ := inside hi
    have := div_le_self nonneg.1 ratio
    exact ⟨by linarith,fun _ ↦ hi⟩
  have strict : 1 < g+s+l := by
    by_cases hb : bulk
    · linarith [gaussian hi hb, nonneg.2.1, nonneg.2.2]
    by_cases hm : intermediate
    · linarith [long hi hm hb, nonneg.1, nonneg.2.1]
    · linarith [reserved hm hb, nonneg.1, nonneg.2.2]
  exact ⟨strict.le, fun h ↦ (strict.not_ge h).elim⟩

/-- Conditions on the finite measures and the subinterval transports.
There is no quantification over separated families in these conditions. -/
structure Data (n k : ℕ) where
  G : Measure n k
  S : Measure n k
  L : Measure n k
  D : ℕ
  u : ℕ → Phase k
  short : D ≤ k
  diff : ∀ i < D, u i ≠ u (i+1)
  pairs : ∀ i < D, Nonempty (BandTransport.Pair n (u i) (u (i+1)) (lowerResidueFinset n 3 k).card)
  prunes : ∀ a b, a+2 ≤ b → b ≤ D → Prunes n u a b (lowerResidueFinset n 3 k).card
  mid : Word n → Prop
  bulk : Word n → Prop
  ρ : ℝ
  C : Word n → ℝ
  cost : G.cost + S.cost + L.cost ≤ (lowerResidueFinset n 3 k).card
  nonneg : ∀ x, 0 ≤ G.load x ∧ 0 ≤ S.load x ∧ 0 ≤ L.load x
  inside : ∀ x, Window u 0 D x →
    1 ≤ C x ∧ 1-ρ-G.load x / C x ≤ S.load x ∧ ρ ≤ L.load x
  gaussian : ∀ x, ¬Window u 0 D x → bulk x → 1 < G.load x
  long : ∀ x, ¬Window u 0 D x → mid x → ¬bulk x → 2 ≤ L.load x
  reserved : ∀ x, ¬mid x → ¬bulk x → 2 ≤ S.load x

theorem exact_of_data (hk : 2 ≤ k) (hn : k < n) (T : Data n k)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
    (B.card = (lowerResidueFinset n 3 k).card ↔
      B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  by_cases large : (lowerResidueFinset n 3 k).card ≤ B.card
  · have full (x : Word n) := combine (T.nonneg x) (T.inside x)
      (T.gaussian x) (T.long x) (T.reserved x)
    have spend := (add_le_add (add_le_add (T.G.bound sep) (T.S.bound sep)) (T.L.bound sep)).trans T.cost
    apply classification hk hn T.short T.u T.diff T.pairs T.prunes sep
    intro x hx
    apply (full x).2
    by_contra! h
    have fail := sum_lt_sum (s := B) (fun x _ ↦ (full x).1) ⟨x,hx,h⟩
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at fail
    exact (fail.trans_le spend).not_ge (Nat.cast_le.mpr large)
  · exact cardinality_and_uniqueness_of_residues hk (by omega) B fun h ↦
      (large (by simpa only [family_lower] using h (lowerMiddleRank n 3))).elim

/-- Largest means maximum cardinality among all labelled families. -/
def Largest (k : ℕ) (B : Finset (Word (k^2))) : Prop :=
  KSeparated (B : Set (Word (k^2))) k ∧
    ∀ A : Finset (Word (k^2)), KSeparated (A : Set (Word (k^2))) k → A.card ≤ B.card

theorem single_of_data (hk : 2 ≤ k) (T : Data (k^2) k)
    {B : Finset (Word (k^2))} (h : Largest k B) :
    (B.image (phase k)).card ≤ 1 := by
  have large := h.2 (lowerResidueFinset (k^2) 3 k) (fun hx hy ↦
    lowerResidueFamily_kSeparated _ _ _ (mem_lowerResidueFinset_iff.mp hx)
      (mem_lowerResidueFinset_iff.mp hy))
  obtain ⟨le,iff⟩ := exact_of_data hk (by nlinarith) T h.1
  have single (r : Phase k) : ((family (k^2) k r).image (phase k)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact (mem_family.mp hx).trans (mem_family.mp hy).symm
  rcases iff.mp (le_antisymm le large) with rfl|rfl
  · rw [← family_lower]; exact single _
  · rw [← family_upper]; exact single _

/-- The finite exceptional squares require no classification or computation. -/
theorem bounded_of_eventual_data
    (tables : ∃ N : ℕ, ∀ k ≥ N, Nonempty (Data (k^2) k)) :
    ∃ C : ℕ, ∀ k : ℕ, ∀ B : Finset (Word (k^2)), Largest k B →
      (B.image (phase k)).card ≤ C := by
  obtain ⟨N,hN⟩ := tables
  refine ⟨3*N+4,fun k B h ↦ ?_⟩
  by_cases big : max N 2 ≤ k
  · exact (single_of_data (by omega) (hN k (by omega)).some h).trans (by omega)
  have le := card_le_univ (B.image (phase k))
  rw [ZMod.card] at le
  omega

end
end WeightedChains.DThree.SquareCover
