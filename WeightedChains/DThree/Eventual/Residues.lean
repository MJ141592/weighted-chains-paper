import WeightedChains.DThree.Eventual.Stability
import WeightedChains.DThree.Eventual.TestBasis

/-! Every extremal family in sufficiently large dimension is a rank residue. -/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset

noncomputable section

private def trace {a b n : ℕ} (F : Blocks a b n) (B : Finset (Word n)) (y : Word b) :
    Finset (Word a) := univ.filter fun u ↦ F.equiv (u,y) ∈ B

private def debt {a b n : ℕ} (F : Blocks a b n) (B : Finset (Word n))
    (T : Finset (Word a)) (y : Word b) : ℝ := 1 - ((T.filter (· ∈ trace F B y)).card : ℝ)

private theorem debt_eq {a b n k : ℕ} (F : Blocks a b n) (B : Finset (Word n))
    {T : Finset (Word a)} (hT : Test k T) (y : Word b) (r : Phase k) :
    ∑ u ∈ T, excess B k r (F.equiv (u,y)) = -debt F B T y := by
  have hphase : ∑ u ∈ T, mark (fun x ↦ phase k x = r) (F.equiv (u,y)) = 1 := by
    rw [← show ∑ x ∈ T.map (F.left y), mark (fun x ↦ phase k x = r) x =
      ∑ u ∈ T, mark (fun x ↦ phase k x = r) (F.equiv (u,y)) by simp]
    rw [sum_mark, (F.left_test y hT).card_family]
    norm_num
  have hmem (u : Word a) : mark (· ∈ B) (F.equiv (u,y)) = mark (· ∈ trace F B y) u := by
    simp [trace,mark]
  simp only [excess, sum_sub_distrib, hphase, hmem, sum_mark, debt, neg_sub]

private theorem nonnegative_debt {a b n k : ℕ} (F : Blocks a b n) {B : Finset (Word n)}
    (hB : KSeparated (B : Set (Word n)) k) {T : Finset (Word a)} (hT : Test k T) (y : Word b) :
    0 ≤ debt F B T y := by
  have h := excess_admissible hB (0 : Phase k) _ (F.left_test y hT)
  simpa only [sum_map, Blocks.left_apply, debt_eq F B hT, neg_nonpos] using h

private theorem good_of_hits {k m : ℕ} (hk : 2 ≤ k) (B : Finset (Word (k+(m+1))))
    (i : Fin (m+1)) (y : Word m) (h : Hits k (trace (special k m i) B y)) : GoodLine B i y := by
  obtain ⟨r,hr⟩ := h.eq_family hk
  let F := special k m i
  refine ⟨r+phase k y, ?_⟩
  intro t u
  let v : Word (k+1) := (0 : Fin (k+1)).insertNth t u
  have he : F.equiv (v,y) = (standard k (m+1)).equiv (u,i.insertNth t y) :=
    special_insert i t u y
  rw [← he]
  have hm : F.equiv (v,y) ∈ B ↔ phase k v = r := by
    have hmem : v ∈ trace F B y ↔ phase k v = r := by rw [hr, mem_family]
    simpa [trace] using hmem
  rw [hm]
  unfold phase
  rw [F.rank_eq, Nat.cast_add, add_left_inj]

/-- In any dimension above k, exact intersection with every test characterises
rank residues. This structural assertion has no growth condition on n. -/
theorem Hits.eq_global_family {k n : ℕ} (hk : 2 ≤ k) (hn : k < n)
    {B : Finset (Word n)} (hB : Hits k B) : ∃ r, B = family n k r := by
  obtain ⟨m,rfl⟩ : ∃ m, n = k+(m+1) := ⟨n-k-1,by omega⟩
  apply eq_family_of_good_lines
  intro i y
  apply good_of_hits hk B i y
  intro T hT
  let F := special k m i
  have he : (T.filter (· ∈ trace F B y)).map (F.left y) = (T.map (F.left y)).filter (· ∈ B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨hut,hub⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_map.mpr ⟨u,hut,rfl⟩,(mem_filter.mp hub).2⟩
    · intro hx
      obtain ⟨hxt,hxb⟩ := mem_filter.mp hx
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hxt
      exact mem_map.mpr ⟨u,mem_filter.mpr ⟨hu,mem_filter.mpr ⟨mem_univ _,hxb⟩⟩,rfl⟩
  change (T.filter (· ∈ trace F B y)).card = 1
  rw [← card_map (F.left y), he]
  exact hB _ (F.left_test y hT)

/-- A colouring into exactly 3k+1 separated classes can only permute the rank
residues. Each class is individually identified even outside the eventual range. -/
theorem colour_class_eq_residue {k n : ℕ} (hk : 2 ≤ k) (hn : k < n)
    {α : Type*} [Fintype α] [DecidableEq α] (colour : Word n → α)
    (hc : Fintype.card α = 3*k+1) (hsep : ∀ a, KSeparated {x | colour x = a} k)
    (a : α) : ∃ r, univ.filter (fun x ↦ colour x = a) = family n k r := by
  apply Hits.eq_global_family hk hn
  intro T hT
  have inj : Set.InjOn colour (T : Set (Word n)) := by
    intro x hx y hy he
    by_contra hne
    obtain ⟨hxy|hyx,hd⟩ := hT.2 x hx y hy
    · exact hd.not_gt (hsep (colour y) he rfl hxy hne)
    · rw [hammingDistance_comm] at hd
      exact hd.not_gt (hsep (colour y) rfl he hyx (Ne.symm hne))
  have hall : T.image colour = univ := eq_univ_of_card _ (by rw [card_image_of_injOn inj,hT.1,hc])
  obtain ⟨x,hx,he⟩ := mem_image.mp (hall ▸ mem_univ a)
  apply card_eq_one.mpr
  refine ⟨x,?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun ⟨hy,hyc⟩ ↦ inj hy hx (hyc.trans he.symm),fun h ↦ h ▸ ⟨hx,he⟩⟩

private theorem bad_le_debts {k m : ℕ} (hk : 2 ≤ k) {B : Finset (Word (k+(m+1)))}
    (hB : KSeparated (B : Set (Word (k+(m+1)))) k) {S : Finset (Finset (Word (k+1)))}
    (hS : Recognises k S) (i : Fin (m+1)) (y : Word m) :
    bad B i y ≤ ∑ T ∈ S, debt (special k m i) B T y := by
  classical
  let F := special k m i
  have hn (T) (hT : T ∈ S) : 0 ≤ debt F B T y :=
    nonnegative_debt F hB (hS.valid T hT) y
  by_cases h : GoodLine B i y
  · rw [bad, if_pos h]
    exact sum_nonneg hn
  · rw [bad, if_neg h]
    have nh : ¬ Hits k (trace F B y) := fun hh ↦ h (good_of_hits hk B i y hh)
    have hnS := mt (hS.hits (trace F B y)) nh
    push Not at hnS
    obtain ⟨T,ht,hm⟩ := hnS
    have hd := hn T ht
    unfold debt at hd
    have hc : (T.filter (· ∈ trace F B y)).card ≤ 1 := by exact_mod_cast (sub_nonneg.mp hd)
    have hz : (T.filter (· ∈ trace F B y)).card = 0 := by omega
    have hsingle := single_le_sum hn ht
    simpa only [debt, hz, Nat.cast_zero, sub_zero] using hsingle

/-- The stability argument only needs a contraction on the complementary coordinates. -/
theorem eq_residue_of_contraction {k m : ℕ} (hk : 2 ≤ k) {e : ℝ} (he : 0 ≤ e)
    (hc : Contracts k m e) {S : Finset (Finset (Word (k+1)))} (hS : Recognises k S)
    (hsmall : (4:ℝ)^(k-1) * 4 * (m+1) * S.card * e < 1)
    (B : Finset (Word (k+(m+1)))) (hB : KSeparated (B : Set (Word (k+(m+1)))) k)
    (hmax : ∀ r, (family (k+(m+1)) k r).card ≤ B.card) : ∃ r, B = family (k+(m+1)) k r := by
  classical
  obtain ⟨r,hr⟩ := stability (by omega) B hB
  let g := excess B k r
  let P := ∑ x, max (g x) 0
  have htotal : 0 ≤ ∑ x, g x := by
    rw [show g = excess B k r from rfl, excess_total]
    exact sub_nonneg.mpr (by exact_mod_cast hmax r)
  have hpay (i : Fin (m+1)) (T) (ht : T ∈ S) :
      ∑ y, debt (special k m i) B T y ≤ e * P := by
    let F := special k m i
    have hdef := deficit_bound_of_contracts he hc F g (excess_admissible hB r) T
    have hT : Test k T := hS.valid T ht
    have hneg (y) : ∑ u ∈ T, g (F.equiv (u,y)) = -debt F B T y := debt_eq F B hT y r
    simp only [hneg, sum_neg_distrib] at hdef
    linarith
  have hbound (i : Fin (m+1)) : ∑ y, bad B i y ≤ S.card * (e * P) := by
    calc
      _ ≤ ∑ y, ∑ T ∈ S, debt (special k m i) B T y :=
        sum_le_sum fun y _ ↦ bad_le_debts hk hB hS i y
      _ = ∑ T ∈ S, ∑ y, debt (special k m i) B T y := sum_comm
      _ ≤ ∑ _T ∈ S, e * P := sum_le_sum (hpay i)
      _ = _ := by simp
  have hall : ∑ i : Fin (m+1), ∑ y, bad B i y ≤ ((m:ℝ)+1) * (S.card * (e * P)) := by
    simpa using (sum_le_sum (s := univ) (fun i _ ↦ hbound i))
  have hP : P ≤ 0 := by
    by_contra! hp
    have hlt := mul_lt_mul_of_pos_right hsmall hp
    change P ≤ _ at hr
    have he := hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hall (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
    linarith only [he,hlt]
  have hsub : B ⊆ family _ k r := by
    intro x hx
    by_contra hn
    have hxg : g x = 1 := by simp [g, excess, mark, hx, mem_family.mpr.mt hn]
    have hsingle := single_le_sum (s := univ) (fun z _ ↦ le_max_right (g z) 0) (mem_univ x)
    change max (g x) 0 ≤ P at hsingle
    rw [hxg] at hsingle
    linarith [le_max_left (1:ℝ) 0]
  exact ⟨r,eq_of_subset_of_card_le hsub (hmax r)⟩

/-- The effective criterion for disjoint tests on blocks of size k. -/
theorem eq_residue_of_criterion {k m s : ℕ} (hk : 2 ≤ k) {q : ℝ} (hC : Cover k q)
    {S : Finset (Finset (Word (k+1)))} (hS : Recognises k S)
    (hs : k*s ≤ m) (hsmall : (4:ℝ)^(k-1) * 4 * (m+1) * S.card * q^s < 1)
    (B : Finset (Word (k+(m+1)))) (hB : KSeparated (B : Set (Word (k+(m+1)))) k)
    (hmax : ∀ r, (family (k+(m+1)) k r).card ≤ B.card) : ∃ r, B = family (k+(m+1)) k r :=
  eq_residue_of_contraction hk (pow_nonneg hC.1 s) (pack hC s hs) hS hsmall B hB hmax

end
end WeightedChains.DThree.Eventual
