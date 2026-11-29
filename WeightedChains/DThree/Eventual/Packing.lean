import WeightedChains.DThree.Eventual.Blocks

/-! Disjoint blocks contract the possible positive excess of a separated family. -/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset

noncomputable section

def Admissible {n : ℕ} (k : ℕ) (g : Word n → ℝ) : Prop :=
  ∀ T, Test k T → ∑ x ∈ T, g x ≤ 0

def Cover (k : ℕ) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∀ G : Word k → ℝ, (∀ u, 0 ≤ G u) →
    ∃ T, Test k T ∧ ∑ u ∈ Tᶜ, G u ≤ q * ∑ u, G u

def ratio (k : ℕ) : ℝ := 1 - 1 / (4:ℝ)^k

theorem ratio_lt (k : ℕ) : ratio k < 1 := by unfold ratio; exact sub_lt_self _ (by positivity)

theorem cover_ratio (k : ℕ) : Cover k (ratio k) := by
  have hc : 1 ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
  refine ⟨by unfold ratio; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hc), ?_⟩
  intro G hG
  obtain ⟨u,_,hu⟩ := exists_max_image univ G univ_nonempty
  obtain ⟨T,hT,hut⟩ := test_through u
  have hm : ∑ x, G x ≤ (4:ℝ)^k * G u := by
    calc
      _ ≤ ∑ _x : Word k, G u := sum_le_sum hu
      _ = _ := by simp
  have hpart := T.sum_compl_add_sum G
  have hsingle : G u ≤ ∑ x ∈ T, G x := single_le_sum (fun x _ ↦ hG x) hut
  have hquot := (div_le_iff₀ (by positivity : (0:ℝ) < 4^k)).mpr (by linarith : ∑ x, G x ≤ G u * 4^k)
  refine ⟨T,hT,?_⟩
  rw [ratio, sub_mul, one_mul, one_div_mul_eq_div]
  linarith

def mark {α : Type*} (p : α → Prop) [DecidablePred p] (x : α) : ℝ := if p x then 1 else 0

theorem sum_mark {α : Type*} {p : α → Prop} [DecidablePred p] (S : Finset α) :
    ∑ x ∈ S, mark p x = ((S.filter p).card : ℝ) := by
  simp [mark]

def excess {n : ℕ} (B : Finset (Word n)) (k : ℕ) (r : Phase k) (x : Word n) : ℝ :=
  mark (· ∈ B) x - mark (fun y ↦ phase k y = r) x

theorem excess_total {n k : ℕ} (B : Finset (Word n)) (r : Phase k) :
    ∑ x, excess B k r x = (B.card : ℝ) - (family n k r).card := by
  simp [excess, sum_sub_distrib, sum_mark, family]

theorem excess_admissible {n k : ℕ} {B : Finset (Word n)}
    (hB : KSeparated (B : Set (Word n)) k) (r : Phase k) : Admissible k (excess B k r) := by
  intro T hT
  rw [show (∑ x ∈ T, excess B k r x) =
    (((T.filter (· ∈ B)).card : ℝ) - (T.filter (fun x ↦ phase k x = r)).card) by
      simp only [excess, sum_sub_distrib, sum_mark], hT.card_family r]
  have := hT.card_separated hB
  exact sub_nonpos.mpr (by exact_mod_cast this)

private theorem split_estimate {a b n : ℕ} (F : Blocks a b n) (T : Finset (Word a))
    (g : Word n → ℝ) (c : ℝ)
    (h : ∀ u, ∑ v, g (F.equiv (u,v)) ≤ c * ∑ v, max (g (F.equiv (u,v))) 0) :
    ∑ x, g x ≤ (∑ v, ∑ u ∈ T, g (F.equiv (u,v))) +
      c * ∑ u ∈ Tᶜ, ∑ v, max (g (F.equiv (u,v))) 0 := by
  rw [F.sum_eq, sum_comm (s := univ) (t := T)]
  have hsplit := T.sum_compl_add_sum (fun u ↦ ∑ v, g (F.equiv (u,v)))
  have hle := sum_le_sum (s := Tᶜ) (fun u _ ↦ h u)
  rw [← mul_sum] at hle
  linarith

theorem Admissible.slice {a b n k : ℕ} {g : Word n → ℝ} (hg : Admissible k g)
    (F : Blocks a b n) (u : Word a) : Admissible k (fun v ↦ g (F.equiv (u,v))) := by
  intro T hT
  simpa only [sum_map, Blocks.right_apply] using hg _ (F.right_test u hT)

/-- After s disjoint blocks, at most a q^s fraction of all positive terms
can contribute to the total excess. -/
theorem pack {k n : ℕ} {q : ℝ} (hC : Cover k q) (s : ℕ) (hs : k*s ≤ n)
    (g : Word n → ℝ) (hg : Admissible k g) : ∑ x, g x ≤ q^s * ∑ x, max (g x) 0 := by
  induction s generalizing n with
  | zero => simpa using sum_le_sum (s := univ) (fun x _ ↦ le_max_left (g x) 0)
  | succ s ih =>
    obtain ⟨b,rfl⟩ : ∃ b, n = k+b := Nat.exists_eq_add_of_le (by rw [Nat.mul_succ] at hs; omega)
    let F := standard k b
    let G (u : Word k) := ∑ v, max (g (F.equiv (u,v))) 0
    obtain ⟨T,hT,hcover⟩ := hC.2 G (fun u ↦ sum_nonneg fun v _ ↦ le_max_right _ _)
    have hchain (v : Word b) : ∑ u ∈ T, g (F.equiv (u,v)) ≤ 0 := by
      simpa only [sum_map, Blocks.left_apply] using hg _ (F.left_test v hT)
    have hneg := sum_nonpos (s := univ) (fun v _ ↦ hchain v)
    have hest := split_estimate F T g (q^s) (fun u ↦
      ih (by rw [Nat.mul_succ] at hs; omega) _ (hg.slice F u))
    have hmul := mul_le_mul_of_nonneg_left hcover (pow_nonneg hC.1 s)
    change q^s * (∑ u ∈ Tᶜ, ∑ v, max (g (F.equiv (u,v))) 0) ≤ _ at hmul
    rw [pow_succ, mul_assoc, F.sum_eq (fun x ↦ max (g x) 0)]
    exact hest.trans ((add_le_of_nonpos_left hneg).trans hmul)

/-- The contraction needed on the coordinates outside a reserved test. -/
def Contracts (k n : ℕ) (e : ℝ) : Prop :=
  ∀ g : Word n → ℝ, Admissible k g → ∑ x, g x ≤ e * ∑ x, max (g x) 0

/-- Reserve one test and contract the excess on its complementary block. -/
theorem deficit_bound_of_contracts {a b n k : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hc : Contracts k b e) (F : Blocks a b n) (g : Word n → ℝ) (hg : Admissible k g)
    (T : Finset (Word a)) :
    ∑ x, g x ≤ (∑ v, ∑ u ∈ T, g (F.equiv (u,v))) + e * ∑ x, max (g x) 0 := by
  have hest := split_estimate F T g e (fun u ↦ hc _ (hg.slice F u))
  rw [F.sum_eq (fun x ↦ max (g x) 0)]
  refine hest.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ he))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ ↦ sum_nonneg fun v _ ↦ le_max_right _ _)

/-- Reserve a test in the first block. Every missed copy can be charged
against the positive mass surviving the blocks in the complementary coordinates. -/
theorem deficit_bound {a b n k : ℕ} {q : ℝ} (hC : Cover k q) (F : Blocks a b n)
    (s : ℕ) (hs : k*s ≤ b) (g : Word n → ℝ) (hg : Admissible k g)
    (T : Finset (Word a)) :
    ∑ x, g x ≤ (∑ v, ∑ u ∈ T, g (F.equiv (u,v))) + q^s * ∑ x, max (g x) 0 := by
  exact deficit_bound_of_contracts (pow_nonneg hC.1 s) (pack hC s hs) F g hg T

end
end WeightedChains.DThree.Eventual
