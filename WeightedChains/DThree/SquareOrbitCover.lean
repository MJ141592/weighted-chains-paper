import WeightedChains.DThree.FibreTypes
import WeightedChains.DThree.Diagonal.OrbitAverage

/-! Averaging finite cliques of digit types over simultaneous coordinate
permutations. The equality statement recovers hits in individual labelled cliques. -/

namespace WeightedChains.DThree.SquareOrbitCover

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.FibreTypes Finset
open WeightedChains.DThree.Diagonal (Perm rotate rotate_distance orbitSum marks)
noncomputable section

variable {n k : ℕ}

/-- The digit type of a labelled word belongs to the corresponding type table. -/
theorem typeOf_mem (x : Word n) : typeOf x ∈ profiles n := by
  apply mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun d ↦ mem_range.mpr ?_), sum_typeOf x⟩
  exact Nat.lt_succ_of_le ((card_filter_le ..).trans_eq (by simp))

/-- The cardinality of a labelled type orbit is its multinomial coefficient.
Extract the same coefficient of the generating polynomial by counting words
and by the multinomial theorem. -/
theorem card_type (t : Counts) (ht : t ∈ profiles n) :
    (univ.filter (fun x : Word n ↦ typeOf x = t)).card = Nat.multinomial univ t := by
  classical
  let f (u : Counts) : Digit →₀ ℕ := Finsupp.indicator univ (fun i _ ↦ u i)
  have hf (u : Counts) (i : Digit) : f u i = u i :=
    Finsupp.indicator_of_mem (mem_univ _) _
  have inj : Function.Injective f := fun u v h ↦ funext fun i ↦
    (hf u i).symm.trans ((DFunLike.congr_fun h i).trans (hf v i))
  have expn (x : Word n) : (∏ i, MvPolynomial.X (x i) : MvPolynomial Digit ℕ) =
      ∏ d, (MvPolynomial.X d) ^ typeOf x d := by
    simpa only [prod_const, typeOf] using
      (prod_fiberwise' univ x (fun d ↦ (MvPolynomial.X d : MvPolynomial Digit ℕ))).symm
  have sum_t : (f t).sum (fun _ m ↦ m) = n := by
    rw [Finsupp.sum_of_support_subset _ (subset_univ _) _ (by simp)]
    simpa only [hf] using (mem_filter.mp ht).2
  have co := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) (f t) n
  rw [if_pos sum_t, ← Finsupp.multinomial_of_support_subset (subset_univ _)] at co
  rw [Fintype.sum_pow, MvPolynomial.coeff_sum] at co
  simp_rw [expn, MvPolynomial.coeff_prod_X_pow] at co
  change (∑ x : Word n, if f t = f (typeOf x) then 1 else 0) = _ at co
  have hco : ⇑(f t) = t := funext (hf t)
  simpa only [hco, inj.eq_iff, eq_comm (a := t), ← card_filter, Nat.cast_id] using co

/-- The fraction of a digit type selected by a labelled family. -/
def density (B : Finset (Word n)) (t : Counts) : ℝ :=
  (B.filter (fun x ↦ typeOf x = t)).card / (Nat.multinomial univ t : ℝ)

theorem density_nonneg (B : Finset (Word n)) (t : Counts) : 0 ≤ density B t := by
  unfold density
  positivity

theorem density_pos_of_mem {B : Finset (Word n)} {x : Word n} (hx : x ∈ B) :
    0 < density B (typeOf x) := by
  apply div_pos _ (Nat.cast_pos.mpr (Nat.multinomial_pos ..))
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)

theorem typeOf_rotate (p : Perm n) (x : Word n) : typeOf (rotate p x) = typeOf x := by
  funext d
  simp only [typeOf, card_filter]
  exact Equiv.sum_comp p fun i ↦ if x i = d then (1 : ℕ) else 0

/-- The uniform coordinate permutation of any representative realizes the
density in its labelled type orbit. -/
theorem density_rotate (B : Finset (Word n)) (x : Word n) :
    density B (typeOf x) * Fintype.card (Perm n) = orbitSum B x := by
  classical
  let t := typeOf x
  let V := B.filter (fun y ↦ typeOf y = t)
  have term (y : Word n) : orbitSum V y = if typeOf y = t then orbitSum B x else 0 := by
    by_cases hy : typeOf y = t
    · rw [if_pos hy, ← Diagonal.orbitSum_same_type (B := B) (x := y) (y := x) (congrFun hy)]
      apply sum_congr rfl
      intro p _
      simp [V, marks, typeOf_rotate, hy]
    · rw [if_neg hy]
      apply sum_eq_zero
      intro p _
      simp [V, marks, typeOf_rotate, hy]
  have h := Diagonal.sum_orbit V
  simp_rw [term] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_type t (typeOf_mem x)] at h
  change (V.card : ℝ) / Nat.multinomial univ t * Fintype.card (Perm n) = _
  have hp : (Nat.multinomial univ t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.multinomial_pos ..)).ne'
  field_simp [hp]
  have eqn : Nat.multinomial univ t * orbitSum B x = Fintype.card (Perm n) * V.card := by
    exact_mod_cast h
  rw [← Nat.cast_mul, mul_comm V.card, ← eqn]
  push_cast
  ring

/-- Integrating an arbitrary type function against the orbit densities
recovers its labelled sum on the family. -/
theorem sum_density (B : Finset (Word n)) (w : Counts → ℝ) :
    ∑ t ∈ profiles n, (Nat.multinomial univ t : ℝ) * w t * density B t =
      ∑ x ∈ B, w (typeOf x) := by
  classical
  rw [← sum_fiberwise_of_maps_to' (fun x (_ : x ∈ B) ↦ typeOf_mem x) w]
  apply sum_congr rfl
  intro t _
  rw [sum_const, nsmul_eq_mul, density]
  have hp : (Nat.multinomial univ t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.multinomial_pos ..)).ne'
  field_simp

/-- A clique in the conflict graph on labelled words. -/
def IsClique (k : ℕ) (W : Finset (Word n)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, (x ≤ y ∨ y ≤ x) ∧ hammingDistance x y ≤ k

/-- One simultaneous labelling witnesses every pair in this set of types. -/
def Realizable (n k : ℕ) (S : Finset Counts) : Prop :=
  ∃ W : Finset (Word n), IsClique k W ∧ W.image typeOf = S

theorem IsClique.type_injective {W : Finset (Word n)} (hW : IsClique k W) :
    Set.InjOn typeOf (W : Set (Word n)) := by
  intro x hx y hy he
  have rank_eq : rank x = rank y := by rw [← rank_type x, ← rank_type y, he]
  rcases (hW x hx y hy).1 with h | h
  · by_contra hn
    exact (rank_strictMono h hn).ne rank_eq
  · by_contra hn
    exact (rank_strictMono h (Ne.symm hn)).ne rank_eq.symm

theorem Realizable.subset_profiles {S : Finset Counts} (h : Realizable n k S) :
    S ⊆ profiles n := by
  obtain ⟨W, _, rfl⟩ := h
  intro t ht
  obtain ⟨x, _, rfl⟩ := mem_image.mp ht
  exact typeOf_mem x

/-- The number of selected members when a single permutation acts on the
entire labelled clique. -/
def hits (B W : Finset (Word n)) (p : Perm n) : ℕ :=
  (W.filter (fun x ↦ rotate p x ∈ B)).card

theorem hits_le_one {B W : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (hW : IsClique k W) (p : Perm n) : hits B W p ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, hxb⟩ := mem_filter.mp hx
  obtain ⟨hy, hyb⟩ := mem_filter.mp hy
  by_contra hn
  have diff : rotate p x ≠ rotate p y := fun e ↦ hn ((rotate p).injective e)
  obtain ⟨h | h, hd⟩ := hW x hx y hy
  · have sep' := sep hxb hyb (fun i ↦ h (p i)) diff
    exact hd.not_gt ((rotate_distance p x y) ▸ sep')
  · have sep' := sep hyb hxb (fun i ↦ h (p i)) (Ne.symm diff)
    rw [rotate_distance, hammingDistance_comm] at sep'
    exact hd.not_gt sep'

theorem sum_density_eq_hits (B : Finset (Word n)) {W : Finset (Word n)} (hW : IsClique k W) :
    (∑ t ∈ W.image typeOf, density B t) * Fintype.card (Perm n) =
      ∑ p : Perm n, (hits B W p : ℝ) := by
  rw [sum_image hW.type_injective, sum_mul]
  simp_rw [density_rotate, orbitSum, Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [hits, marks, card_filter, Nat.cast_sum]

/-- A realizable type clique can contain at most one selected member on
average, even for a family that is asymmetric in the coordinate labels. -/
theorem Realizable.density_le {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    {S : Finset Counts} (h : Realizable n k S) : ∑ t ∈ S, density B t ≤ 1 := by
  obtain ⟨W, hW, rfl⟩ := h
  have pos : (0 : ℝ) < Fintype.card (Perm n) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [sum_density_eq_hits B hW, one_mul]
  simpa using sum_le_sum (s := univ) (fun (p : Perm n) _ ↦
    (show (hits B W p : ℝ) ≤ 1 by exact_mod_cast hits_le_one sep hW p))

/-- A tight average forces an actual hit for every simultaneous permutation
and every realization of these types. -/
theorem hits_of_density_eq_one {B W : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (hW : IsClique k W) (tight : ∑ t ∈ W.image typeOf, density B t = 1) (p : Perm n) :
    hits B W p = 1 := by
  have eqn := sum_density_eq_hits B hW
  rw [tight, one_mul] at eqn
  have upper (q : Perm n) (_ : q ∈ univ) : (hits B W q : ℝ) ≤ 1 := by
    exact_mod_cast hits_le_one sep hW q
  have eqs : (∑ q : Perm n, (hits B W q : ℝ)) = ∑ _q : Perm n, (1 : ℝ) := by simp [← eqn]
  exact_mod_cast (sum_eq_sum_iff_of_le upper).mp eqs p (mem_univ _)

variable {ι : Type*} [Fintype ι]

/-- Total weight of cliques incident to a digit type. -/
def incidence (rows : ι → Finset Counts) (weight : ι → ℝ) (t : Counts) : ℝ :=
  ∑ i, if t ∈ rows i then weight i else 0

theorem sum_incidence (rows : ι → Finset Counts) (f : Counts → ℝ)
    (w : ι → ℝ) (valid : ∀ i, rows i ⊆ profiles n) :
    (∑ t ∈ profiles n, incidence rows w t * f t) = ∑ i, w i * ∑ t ∈ rows i, f t := by
  classical
  simp only [incidence, sum_mul, mul_sum, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1
  ext t
  exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨valid i h, h⟩⟩

/-- The base price is per labelled word. Explicit clique weights are total
masses on digit types. -/
def orbitPrice (rows : ι → Finset Counts) (weight : ι → ℝ) (base : Counts → ℝ)
    (t : Counts) : ℝ :=
  Nat.multinomial univ t * base t + incidence rows weight t

theorem sum_orbitPrice (rows : ι → Finset Counts) (weight : ι → ℝ) (base : Counts → ℝ)
    (valid : ∀ i, rows i ⊆ profiles n) (B : Finset (Word n)) :
    ∑ t ∈ profiles n, orbitPrice rows weight base t * density B t =
      (∑ x ∈ B, base (typeOf x)) + ∑ i, weight i * ∑ t ∈ rows i, density B t := by
  simp only [orbitPrice, add_mul, sum_add_distrib]
  rw [sum_density, sum_incidence rows (density B) weight valid]

private theorem sum_target (B : Finset (Word n)) (scale : ℝ) :
    (∑ t ∈ profiles n, (scale * Nat.multinomial univ t) * density B t) =
      scale * B.card := by
  calc
    _ = ∑ t ∈ profiles n, (Nat.multinomial univ t : ℝ) * scale * density B t :=
      sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [sum_density]; simp [mul_comm]

/-- Equality forces support in the two stated phases and hits in every
labelling of every positive row. -/
structure Saturates (B : Finset (Word n)) (r s : Phase k) (rows : ι → Finset Counts)
    (weight : ι → ℝ) : Prop where
  support : ∀ x ∈ B, phase k x = r ∨ phase k x = s
  hit : ∀ i, 0 < weight i → ∀ W : Finset (Word n), IsClique k W → W.image typeOf = rows i →
    ∀ p : Perm n, hits B W p = 1

/-- A bound on the total cost suffices when incidence is checked from below.
Strict coverage excludes each outside type separately. Equality also forces
every positive individual row to attain its packing inequality. -/
theorem bound_and_saturation_of_cost (rows : ι → Finset Counts) (weight : ι → ℝ)
    (base : Counts → ℝ) (r s : Phase k) (scale faceCost : ℝ) (hscale : 0 < scale)
    (realized : ∀ i, Realizable n k (rows i)) (nonneg : ∀ i, 0 ≤ weight i)
    (cover : ∀ t ∈ profiles n, scale * Nat.multinomial univ t ≤ orbitPrice rows weight base t)
    (outside : ∀ t ∈ profiles n, (typeRank t : Phase k) ≠ r → (typeRank t : Phase k) ≠ s →
      scale * Nat.multinomial univ t < orbitPrice rows weight base t)
    (cost : faceCost + ∑ i, weight i ≤ scale * (family n k r).card)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (face : ∑ x ∈ B, base (typeOf x) ≤ faceCost) :
    B.card ≤ (family n k r).card ∧
      (B.card = (family n k r).card → Saturates B r s rows weight) := by
  classical
  let P := orbitPrice rows weight base
  let target (t : Counts) : ℝ := scale * Nat.multinomial univ t
  let load (i : ι) := ∑ t ∈ rows i, density B t
  have atType (t : Counts) (ht : t ∈ profiles n) :
      target t * density B t ≤ P t * density B t :=
    mul_le_mul_of_nonneg_right (cover t ht) (density_nonneg B t)
  have atRow (i : ι) (_ : i ∈ univ) : weight i * load i ≤ weight i :=
    mul_le_of_le_one_right (nonneg i) ((realized i).density_le sep)
  have lower := sum_le_sum atType
  have upper := sum_le_sum atRow
  have leftSum : ∑ t ∈ profiles n, target t * density B t = scale * B.card := sum_target B scale
  have rightSum : ∑ t ∈ profiles n, P t * density B t =
      (∑ x ∈ B, base (typeOf x)) + ∑ i, weight i * load i :=
    sum_orbitPrice rows weight base (fun i ↦ (realized i).subset_profiles) B
  have bound : scale * B.card ≤ scale * (family n k r).card := by linarith
  refine ⟨by exact_mod_cast (mul_le_mul_iff_right₀ hscale).mp bound, ?_⟩
  intro eqn
  have same := congrArg (fun m : ℕ ↦ scale * (m : ℝ)) eqn
  have tightTypes : (∑ t ∈ profiles n, target t * density B t) =
      ∑ t ∈ profiles n, P t * density B t := by linarith
  have tightRows : (∑ i, weight i * load i) = ∑ i, weight i := by
    linarith
  constructor
  · intro x hx
    by_contra! misses
    have off : (typeRank (typeOf x) : Phase k) ≠ r ∧ (typeRank (typeOf x) : Phase k) ≠ s := by
      simpa only [rank_type, phase] using misses
    have lt := mul_lt_mul_of_pos_right (outside _ (typeOf_mem x) off.1 off.2) (density_pos_of_mem hx)
    exact lt.ne ((sum_eq_sum_iff_of_le atType).mp tightTypes _ (typeOf_mem x))
  · intro i hi W hW eqW p
    have eqLoad := (sum_eq_sum_iff_of_le atRow).mp tightRows i (mem_univ _)
    have tight : load i = 1 := mul_left_cancel₀ hi.ne' (eqLoad.trans (mul_one _).symm)
    exact hits_of_density_eq_one sep hW (eqW ▸ tight) p

theorem density_family (r : Phase k) {t : Counts} (ht : t ∈ profiles n) :
    density (family n k r) t = if (typeRank t : Phase k) = r then 1 else 0 := by
  classical
  have member (x : Word n) (hx : typeOf x = t) : x ∈ family n k r ↔ (typeRank t : Phase k) = r := by
    rw [← hx, rank_type, mem_family]
    rfl
  unfold density
  by_cases h : (typeRank t : Phase k) = r
  · have eqn : (family n k r).filter (fun x ↦ typeOf x = t) =
        univ.filter (fun x : Word n ↦ typeOf x = t) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hx ↦ ⟨(member x hx).mpr h, hx⟩⟩
    rw [eqn, card_type t ht, if_pos h, div_self (Nat.cast_pos.mpr (Nat.multinomial_pos ..)).ne']
  · have empty : (family n k r).filter (fun x ↦ typeOf x = t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨mem, eqn⟩ := mem_filter.mp hx
      exact h ((member x eqn).mp mem)
    simp [empty, h]

/-- Exact central incidences determine the budget when the distinguished
central phase meets every used clique once. -/
theorem bound_and_saturation (rows : ι → Finset Counts) (weight : ι → ℝ)
    (base : Counts → ℝ) (r s : Phase k) (scale : ℝ) (hscale : 0 < scale)
    (realized : ∀ i, Realizable n k (rows i)) (nonneg : ∀ i, 0 ≤ weight i)
    (central : ∀ t ∈ profiles n, (typeRank t : Phase k) = r ∨ (typeRank t : Phase k) = s →
      orbitPrice rows weight base t = scale * Nat.multinomial univ t)
    (outside : ∀ t ∈ profiles n, (typeRank t : Phase k) ≠ r → (typeRank t : Phase k) ≠ s →
      scale * Nat.multinomial univ t < orbitPrice rows weight base t)
    (once : ∀ i, 0 < weight i → ((rows i).filter (fun t ↦ (typeRank t : Phase k) = r)).card = 1)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (face : ∑ x ∈ B, base (typeOf x) ≤ ∑ x ∈ family n k r, base (typeOf x)) :
    B.card ≤ (family n k r).card ∧
      (B.card = (family n k r).card → Saturates B r s rows weight) := by
  classical
  let A := family n k r
  have paid := sum_orbitPrice rows weight base (fun i ↦ (realized i).subset_profiles) A
  have row (i : ι) (_ : i ∈ univ) : weight i * (∑ t ∈ rows i, density A t) = weight i := by
    rcases (nonneg i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    have e : (∑ t ∈ rows i, density A t) = 1 := by
      calc
        _ = ∑ t ∈ rows i, if (typeRank t : Phase k) = r then (1 : ℝ) else 0 :=
          sum_congr rfl fun t ht ↦ density_family r ((realized i).subset_profiles ht)
        _ = _ := by rw [← sum_filter]; simp [once i h]
    rw [e, mul_one]
  have each (t : Counts) (ht : t ∈ profiles n) :
      orbitPrice rows weight base t * density A t =
        (scale * Nat.multinomial univ t) * density A t := by
    by_cases hr : (typeRank t : Phase k) = r
    · rw [central t ht (Or.inl hr)]
    · rw [density_family r ht, if_neg hr, mul_zero, mul_zero]
  rw [sum_congr rfl row, sum_congr rfl each, sum_target] at paid
  apply bound_and_saturation_of_cost rows weight base r s scale _ hscale realized nonneg _ outside
    paid.symm.le B sep face
  intro t ht
  by_cases hr : (typeRank t : Phase k) = r
  · exact (central t ht (Or.inl hr)).ge
  by_cases hs : (typeRank t : Phase k) = s
  · exact (central t ht (Or.inr hs)).ge
  exact (outside t ht hr hs).le

omit [Fintype ι] in
/-- A positive two-type row forces a selected endpoint in each labelled
representative of the edge, regardless of how its coordinates were matched. -/
theorem Saturates.edge {B : Finset (Word n)} {r s : Phase k} {rows : ι → Finset Counts}
    {weight : ι → ℝ} (sat : Saturates B r s rows weight) {i : ι} (pos : 0 < weight i)
    {x y : Word n} (comp : x ≤ y ∨ y ≤ x) (dist : hammingDistance x y ≤ k)
    (row : rows i = {typeOf x, typeOf y}) : x ∈ B ∨ y ∈ B := by
  classical
  have clique : IsClique k {x,y} := by
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · exact ⟨comp, dist⟩
    · exact ⟨comp.symm, (hammingDistance_comm _ _) ▸ dist⟩
    · simp
  have eqn := sat.hit i pos {x,y} clique (by simp [row]) 1
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < hits B {x,y} 1 by rw [eqn]; norm_num)
  obtain ⟨hz, hb⟩ := mem_filter.mp hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Or.inl hb
  · exact Or.inr hb

/-- A sum over all labelled words groups into one multinomial coefficient
times the summand for every digit type. -/
theorem sum_types (f : Counts → ℝ) :
    (∑ x : Word n, f (typeOf x)) = ∑ t ∈ profiles n, (Nat.multinomial univ t : ℝ) * f t := by
  classical
  rw [← sum_fiberwise_of_maps_to' (fun x (_ : x ∈ (univ : Finset (Word n))) ↦ typeOf_mem x) f]
  exact sum_congr rfl fun t ht ↦ by rw [sum_const, nsmul_eq_mul, card_type t ht]

/-- Dividing an exterior orbit's total mass by its population and the
number of orientations gives exactly the stated face cost. -/
theorem wordWeight_cost (z : Counts → ℕ) (hkn : k ≤ n) {den : ℕ} (hd : 0 < den) :
    n.choose k * (∑ y : Word (n-k), wordWeight n k den z (typeOf y)) =
      (∑ t ∈ profiles (n-k), (z t : ℝ)) / den := by
  rw [sum_types, mul_sum, sum_div]
  apply sum_congr rfl
  intro t _
  have hc : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'
  have hm : (Nat.multinomial univ t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.multinomial_pos ..)).ne'
  have hden : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  unfold wordWeight
  field_simp

/-- Per-word face price at the scale clearing the local rank denominators.
The argument `z` assigns a total integer mass to each exterior type. -/
def faceBase (n k common : ℕ) (z : Counts → ℕ) (t : Counts) : ℝ :=
  common * typePrice k (wordWeight n k 1 z) t

/-- The whole type's face incidence is the integer convolution used in
the finite certificate. -/
theorem faceBase_mass {common : ℕ} (z recip : Counts → ℕ) (hkn : k ≤ n) (hc : 0 < common)
    (width : ∀ u ∈ profiles k, (recip u : ℝ) * Diagonal.size k (typeRank u) = common)
    {t : Counts} (ht : t ∈ profiles n) :
    (Nat.multinomial univ t : ℝ) * faceBase n k common z t =
      (∑ u ∈ profiles k, if u ≤ t then Nat.multinomial univ u * recip u * z (t-u) else 0 : ℕ) := by
  have norm := price_normalization (den := 1) hkn (by norm_num) hc z recip width ht
  rw [mul_one, Nat.cast_mul] at norm
  unfold faceBase
  convert norm using 1
  ring

/-- All separated families obey the integer face budget. -/
theorem faceBase_le_cost (z : Counts → ℕ) (hkn : k ≤ n) (common : ℕ)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    (∑ x ∈ B, faceBase n k common z (typeOf x)) ≤
      common * ∑ t ∈ profiles (n-k), (z t : ℝ) := by
  have h := typePrice_le_cost _ (wordWeight_nonneg n k 1 z) B sep
  rw [wordWeight_cost z hkn (by norm_num : 0 < 1), Nat.cast_one, div_one] at h
  simpa only [faceBase, ← mul_sum] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg common)

/-- The face budget is exact on every rank residue. -/
theorem faceBase_family_cost (z : Counts → ℕ) (hkn : k ≤ n) (common : ℕ) (r : Phase k) :
    ∑ x ∈ family n k r, faceBase n k common z (typeOf x) =
      common * ∑ t ∈ profiles (n-k), (z t : ℝ) := by
  simp only [faceBase, ← mul_sum, typePrice_family_cost, wordWeight_cost z hkn (by norm_num : 0 < 1),
    Nat.cast_one, div_one]

/-- Integer coverage of a digit type by normalized faces and explicit rows. -/
def integerPrice (k : ℕ) (rows : ι → Finset Counts) (weight : ι → ℕ) (z recip : Counts → ℕ)
    (t : Counts) : ℕ :=
  (∑ u ∈ profiles k, if u ≤ t then Nat.multinomial univ u * recip u * z (t-u) else 0) +
    ∑ i, if t ∈ rows i then weight i else 0

theorem orbitPrice_eq_integerPrice (rows : ι → Finset Counts) (weight : ι → ℕ)
    (z recip : Counts → ℕ) {common : ℕ} (hkn : k ≤ n) (hc : 0 < common)
    (width : ∀ u ∈ profiles k, (recip u : ℝ) * Diagonal.size k (typeRank u) = common)
    {t : Counts} (ht : t ∈ profiles n) :
    orbitPrice rows (fun i ↦ weight i) (faceBase n k common z) t =
      integerPrice k rows weight z recip t := by
  rw [orbitPrice, faceBase_mass z recip hkn hc width ht]
  simp only [integerPrice, incidence, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

/-- A fully integral certificate interface. All price tests, the budget,
and the exterior and explicit clique weights are natural numbers. -/
theorem bound_and_saturation_integer (rows : ι → Finset Counts) (weight : ι → ℕ)
    (z recip : Counts → ℕ) (r s : Phase k) (common scale : ℕ)
    (hkn : k ≤ n) (hc : 0 < common) (hs : 0 < scale)
    (width : ∀ u ∈ profiles k, (recip u : ℝ) * Diagonal.size k (typeRank u) = common)
    (realized : ∀ i, Realizable n k (rows i))
    (cover : ∀ t ∈ profiles n, scale * Nat.multinomial univ t ≤ integerPrice k rows weight z recip t)
    (outside : ∀ t ∈ profiles n, (typeRank t : Phase k) ≠ r → (typeRank t : Phase k) ≠ s →
      scale * Nat.multinomial univ t < integerPrice k rows weight z recip t)
    (cost : common * (∑ t ∈ profiles (n-k), z t) + ∑ i, weight i ≤ scale * (family n k r).card)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    B.card ≤ (family n k r).card ∧
      (B.card = (family n k r).card → Saturates B r s rows (fun i ↦ weight i)) := by
  apply bound_and_saturation_of_cost rows (fun i ↦ weight i) (faceBase n k common z) r s scale
    (common * ∑ t ∈ profiles (n-k), (z t : ℝ)) (Nat.cast_pos.mpr hs) realized
    (fun i ↦ Nat.cast_nonneg _) _ _ _ B sep (faceBase_le_cost z hkn common B sep)
  · intro t ht
    rw [orbitPrice_eq_integerPrice rows weight z recip hkn hc width ht]
    exact_mod_cast cover t ht
  · intro t ht hr hs'
    rw [orbitPrice_eq_integerPrice rows weight z recip hkn hc width ht]
    exact_mod_cast outside t ht hr hs'
  · exact_mod_cast cost

end
end WeightedChains.DThree.SquareOrbitCover
