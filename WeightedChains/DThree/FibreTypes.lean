import WeightedChains.DThree.FibrePrices

/-! Counting coordinate fibres by their active digit multiplicities. -/
namespace WeightedChains.DThree.FibreTypes
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Diagonal Finset

abbrev Counts := Digit → ℕ

instance (u t : Counts) : Decidable (u ≤ t) :=
  inferInstanceAs (Decidable (∀ i, u i ≤ t i))

/-- The digit multiplicities on a set of coordinates. -/
def onSet {n : ℕ} (x : Word n) (s : Finset (Fin n)) : Counts :=
  fun a ↦ (s.filter fun i ↦ x i = a).card

theorem sum_onSet {n : ℕ} (x : Word n) (s : Finset (Fin n)) :
    ∑ a, onSet x s a = s.card := by
  simpa [onSet] using sum_card_fiberwise_eq_card_filter s univ x

/-- All multiplicity vectors of mass k. -/
def profiles (k : ℕ) : Finset Counts :=
  (Fintype.piFinset fun _ : Digit ↦ range (k+1)).filter fun u ↦ ∑ a, u a = k

theorem onSet_mem {n : ℕ} (x : Word n) (s : Finset (Fin n)) :
    onSet x s ∈ profiles s.card := by
  apply mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr fun d ↦ mem_range.mpr ?_,sum_onSet x s⟩
  exact Nat.lt_succ_of_le (card_filter_le ..)

private def bin {n : ℕ} (x : Word n) (d : Digit) : Finset (Fin n) :=
  univ.filter fun i ↦ x i = d

private theorem recover_bin {n : ℕ} {x : Word n} {u : Counts}
    (v : ∀ a, ↥((bin x a).powersetCard (u a))) (d : Digit) :
    ((univ.biUnion fun a ↦ (v a).val).filter fun i ↦ x i = d) = (v d).val := by
  ext i
  constructor
  · intro h
    obtain ⟨hh, hd⟩ := mem_filter.mp h
    obtain ⟨a, _,ha⟩ := mem_biUnion.mp hh
    have e : x i = a := (mem_filter.mp ((mem_powersetCard.mp (v a).property).1 ha)).2
    rwa [← hd, e]
  · intro h
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨d,mem_univ _,h⟩,
      (mem_filter.mp ((mem_powersetCard.mp (v d).property).1 h)).2⟩

/-- A subset with a prescribed type is specified by choosing positions
independently in each digit class. -/
private def chooseEquiv {n : ℕ} (x : Word n) (u : Counts) :
    ↥(univ.filter fun s : Finset (Fin n) ↦ onSet x s = u) ≃
    (∀ d, ↥((bin x d).powersetCard (u d))) where
  toFun s d := ⟨s.val.filter fun i ↦ x i = d, mem_powersetCard.mpr
    ⟨fun i hi ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
      congrFun (mem_filter.mp s.property).2 d⟩⟩
  invFun v := ⟨univ.biUnion fun a ↦ (v a).val, mem_filter.mpr ⟨mem_univ _,by
    funext d
    unfold onSet
    rw [recover_bin]
    exact (mem_powersetCard.mp (v d).property).2⟩⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    simp
  right_inv v := by
    funext d
    exact Subtype.ext (recover_bin v d)

/-- The exact multivariate hypergeometric coefficient. -/
theorem card_fibre {n : ℕ} (x : Word n) (u : Counts) :
    (univ.filter fun s : Finset (Fin n) ↦ onSet x s = u).card =
      ∏ d, (typeOf x d).choose (u d) := by
  classical
  have eq := Fintype.card_congr (chooseEquiv x u)
  rw [Fintype.card_pi, Fintype.card_coe] at eq
  rw [eq]
  exact prod_congr rfl fun d _ ↦ (Fintype.card_coe _).trans (card_powersetCard ..)

/-- Apply a price to each active type and sum over every k-coordinate fibre. -/
theorem sum_by_type {n k : ℕ} (x : Word n) (w : Counts → ℝ) :
    ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, w (onSet x s) =
      ∑ u ∈ profiles k, (∏ d, ((typeOf x d).choose (u d) : ℝ)) * w u := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard k
  have hs : ∀ s ∈ S, onSet x s ∈ profiles k := fun s h ↦
    (mem_powersetCard.mp h).2 ▸ onSet_mem x s
  rw [← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro u hu
  have hk : ∑ d, u d = k := (mem_filter.mp hu).2
  have e : S.filter (fun s ↦ onSet x s = u) = univ.filter (fun s ↦ onSet x s = u) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, S, mem_powersetCard, subset_univ]
    exact ⟨And.right, fun eq ↦ ⟨(sum_onSet x s).symm.trans (eq ▸ hk),eq⟩⟩
  calc
    _ = ∑ _s ∈ S.filter (fun s ↦ onSet x s = u), w u :=
      sum_congr rfl fun s h ↦ congrArg w (mem_filter.mp h).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, e, card_fibre, Nat.cast_prod]



/-- The four entries in the type tables. -/
def quad (a b c d : ℕ) : Counts := ![a,b,c,d]

/-- Enumerate profiles using only the three free entries. -/
theorem sum_profiles {R : Type*} [AddCommMonoid R] (k : ℕ) (F : Counts → R) :
    ∑ u ∈ profiles k, F u =
      ∑ a ∈ range (k+1), ∑ b ∈ range (k-a+1), ∑ c ∈ range (k-a-b+1),
        F (quad a b c (k-a-b-c)) := by
  classical
  let J (a : ℕ) := (range (k-a+1)).sigma fun b ↦ range (k-a-b+1)
  let I := (range (k+1)).sigma J
  let g (i : Σ _a : ℕ, Σ _b : ℕ, ℕ) := quad i.1 i.2.1 i.2.2 (k-i.1-i.2.1-i.2.2)
  have hu (u : Counts) (mem : u ∈ profiles k) : u 0+u 1+u 2+u 3 = k := by
    simpa only [Fin.sum_univ_four] using (mem_filter.mp mem).2
  have bij : ∑ u ∈ profiles k, F u = ∑ i ∈ I, F (g i) := by
    apply sum_bij' (fun u _ ↦ ⟨u 0,⟨u 1,u 2⟩⟩) (fun i _ ↦ g i)
    · intro u h
      have := hu u h
      simp only [I, J, mem_sigma, mem_range]
      omega
    · rintro ⟨a,b,c⟩ h
      simp only [I, J, mem_sigma, mem_range] at h
      apply mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr (fun d ↦ mem_range.mpr ?_),?_⟩
      · fin_cases d <;> simp [g,quad] <;> omega
      · simp [Fin.sum_univ_four,g,quad]; omega
    · intro u h
      have := hu u h
      funext d
      fin_cases d <;> simp [g,quad]
      omega
    · rintro ⟨a,b,c⟩ _
      rfl
    · intro u h
      apply congrArg F
      have := hu u h
      funext d
      fin_cases d <;> simp [g,quad]
      omega
  rw [bij, sum_sigma]
  apply sum_congr rfl
  intro a _
  rw [sum_sigma]

/-- Choosing positions from each digit class agrees with first choosing the
active positions, then separately ordering the active and exterior letters. -/
theorem choose_multinomial {n k : ℕ} {t u : Counts} (ht : ∑ i, t i = n)
    (hu : ∑ i, u i = k) (hle : u ≤ t) :
    (∏ i, (t i).choose (u i)) * Nat.multinomial univ t =
      n.choose k * Nat.multinomial univ u * Nat.multinomial univ (t-u) := by
  let z := t-u
  let P (v : Counts) := ∏ i, (v i).factorial
  have spec (v : Counts) : P v * Nat.multinomial univ v = (∑ i, v i).factorial :=
    Nat.multinomial_spec ..
  have prod_eq : (∏ i, (t i).choose (u i)) * P u * P z = P t := by
    unfold P
    simp only [← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ Nat.choose_mul_factorial_mul_factorial (hle i)
  have hsum : (∑ i, z i) + k = n := by
    rw [← hu,← ht,← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
  have hz : ∑ i, z i = n-k := by omega
  have hnk : k ≤ n := by omega
  have hpositive : 0 < P u * P z := by
    dsimp [P]; positivity
  apply Nat.eq_of_mul_eq_mul_right hpositive
  calc
    ((∏ i, (t i).choose (u i)) * Nat.multinomial univ t) * (P u * P z) =
        ((∏ i, (t i).choose (u i)) * P u * P z) * Nat.multinomial univ t := by ac_rfl
    _ = n.factorial := by rw [prod_eq,spec,ht]
    _ = (n.choose k * (P u * Nat.multinomial univ u) * (P z * Nat.multinomial univ z)) := by
      rw [spec,spec,hu,hz,Nat.choose_mul_factorial_mul_factorial hnk]
    _ = _ := by dsimp [z]; ac_rfl

noncomputable section

/-- Number the active and inactive coordinates separately. -/
private def read {n a : ℕ} {s : Finset (Fin n)} (e : ↥s ≃ Fin a) (x : Word n) : Word a :=
  fun i ↦ x (e.symm i).val

private theorem read_sum {n a : ℕ} {R : Type*} [AddCommMonoid R] {s : Finset (Fin n)}
    (e : ↥s ≃ Fin a) (f : Fin n → R) :
    ∑ j, f (e.symm j).val = ∑ i ∈ s, f i := by
  rw [← sum_attach s]
  exact e.symm.sum_comp (fun i ↦ f i.val)

private theorem type_read {n a : ℕ} {s : Finset (Fin n)} (e : ↥s ≃ Fin a) (x : Word n) :
    typeOf (read e x) = onSet x s := by
  funext d
  change (univ.filter (fun i ↦ x (e.symm i).val = d)).card =
    (s.filter (fun i ↦ x i = d)).card
  rw [card_filter,card_filter]
  exact read_sum e (fun i ↦ if x i = d then 1 else 0)

private def divide {n a b : ℕ} {s : Finset (Fin n)} (e : ↥s ≃ Fin a) (f : ↥(sᶜ) ≃ Fin b) :
    Word n ≃ Word a × Word b where
  toFun x := (read e x,read f x)
  invFun z i := if h : i ∈ s then z.1 (e ⟨i,h⟩) else z.2 (f ⟨i,mem_compl.mpr h⟩)
  left_inv x := by
    funext i
    by_cases h : i ∈ s <;> simp [h,read]
  right_inv z := by
    apply Prod.ext <;> funext i
    · simp [read, (e.symm i).property]
    · simp [read, mem_compl.mp (f.symm i).property]

private theorem distance_sum {n : ℕ} (x y : Word n) :
    hammingDistance x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  simp [hammingDistance,differingCoordinates,card_filter]

private theorem split_sum {n a b : ℕ} {R : Type*} [AddCommMonoid R] {s : Finset (Fin n)}
    (e : ↥s ≃ Fin a) (f : ↥(sᶜ) ≃ Fin b) (h : Fin n → R) :
    ∑ i, h i = (∑ i, h (e.symm i).val) + ∑ i, h (f.symm i).val := by
  rw [read_sum,read_sum,sum_add_sum_compl]

private def onCoords {n a b : ℕ} {s : Finset (Fin n)} (e : ↥s ≃ Fin a) (f : ↥(sᶜ) ≃ Fin b) :
    Blocks a b n where
  equiv := (divide e f).symm
  rank_eq u v := by
    obtain ⟨x,hx⟩ := (divide e f).surjective (u,v)
    rw [← hx, Equiv.symm_apply_apply]
    have hu := congrArg Prod.fst hx
    have hv := congrArg Prod.snd hx
    change read e x = u at hu
    change read f x = v at hv
    rw [← hu,← hv]
    exact split_sum e f (fun i ↦ (x i).val)
  le_iff u v u' v' := by
    obtain ⟨x,hx⟩ := (divide e f).surjective (u,v)
    obtain ⟨y,hy⟩ := (divide e f).surjective (u',v')
    rw [← hx,← hy,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    have hu := congrArg Prod.fst hx
    have hv := congrArg Prod.snd hx
    have hu' := congrArg Prod.fst hy
    have hv' := congrArg Prod.snd hy
    change read e x = u at hu
    change read f x = v at hv
    change read e y = u' at hu'
    change read f y = v' at hv'
    subst u v u' v'
    constructor
    · exact fun h ↦ ⟨fun i ↦ h _,fun i ↦ h _⟩
    · rintro ⟨he,hf⟩ i
      by_cases h : i ∈ s
      · simpa [read] using he (e ⟨i,h⟩)
      · simpa [read] using hf (f ⟨i,mem_compl.mpr h⟩)
  dist_eq u v u' v' := by
    obtain ⟨x,hx⟩ := (divide e f).surjective (u,v)
    obtain ⟨y,hy⟩ := (divide e f).surjective (u',v')
    have hu := congrArg Prod.fst hx
    have hv := congrArg Prod.snd hx
    have hu' := congrArg Prod.fst hy
    have hv' := congrArg Prod.snd hy
    change read e x = u at hu
    change read f x = v at hv
    change read e y = u' at hu'
    change read f y = v' at hv'
    change hammingDistance ((divide e f).symm (u,v)) ((divide e f).symm (u',v')) = _
    rw [← hx,← hy,Equiv.symm_apply_apply,Equiv.symm_apply_apply,← hu,← hv,← hu',← hv']
    simp only [distance_sum]
    exact split_sum e f (fun i ↦ if x i ≠ y i then 1 else 0)

/-- Rank read directly from a digit-count vector. -/
def typeRank (t : Counts) : ℕ := ∑ d, d.val * t d

theorem rank_type {n : ℕ} (x : Word n) : typeRank (typeOf x) = rank x := by
  unfold typeRank rank
  rw [← sum_fiberwise univ x (fun i ↦ (x i).val)]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ _i ∈ univ.filter (fun i ↦ x i = a), a.val := by
      rw [sum_const, nsmul_eq_mul,Nat.mul_comm]; rfl
    _ = _ := sum_congr rfl fun i h ↦ (congrArg Fin.val (mem_filter.mp h).2).symm

theorem type_compl {n : ℕ} (x : Word n) (s : Finset (Fin n)) :
    onSet x sᶜ = typeOf x - onSet x s := by
  funext d
  change (sᶜ.filter (fun i ↦ x i = d)).card =
    (univ.filter (fun i ↦ x i = d)).card - (s.filter (fun i ↦ x i = d)).card
  rw [← card_sdiff_of_subset (s :=  s.filter fun i ↦ x i = d)
    (t := univ.filter fun i ↦ x i = d)
    (fun i h ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)]
  congr 1
  ext i
  simp
  tauto

/-- Unnormalized fibre prices. A common factor such as the number of active
coordinate subsets can be included in the exterior weights. -/
def typePrice (k : ℕ) (w : Counts → ℝ) (t : Counts) : ℝ :=
  ∑ u ∈ profiles k, (∏ d, ((t d).choose (u d) : ℝ)) * (w (t-u) / size k (typeRank u))

private abbrev Choices (n k : ℕ) := ↥((univ : Finset (Fin n)).powersetCard k)

private def active {n k : ℕ} (s : Choices n k) : ↥s.val ≃ Fin k :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact (mem_powersetCard.mp s.property).2)

private def exterior {n k : ℕ} (s : Choices n k) : ↥(s.valᶜ) ≃ Fin (n-k) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card_compl,Fintype.card_fin,
    (mem_powersetCard.mp s.property).2])

private def blocks {n k : ℕ} (s : Choices n k) := onCoords (active s) (exterior s)

private theorem price_sum {n k : ℕ} (w : Counts → ℝ) (x : Word n) :
    ∑ s : Choices n k, FibrePrices.price (blocks s) (fun y ↦ w (typeOf y)) x =
      typePrice k w (typeOf x) := by
  let s := (univ : Finset (Fin n)).powersetCard k
  have single (i : Choices n k) :
      FibrePrices.price (blocks i) (fun y ↦ w (typeOf y)) x =
      w (typeOf x-onSet x i.val) / size k (typeRank (onSet x i.val)) := by
    change w (typeOf (read (exterior i) x)) / size k (rank (read (active i) x)) = _
    rw [← rank_type, type_read, type_read, type_compl]
  calc
    _ = ∑ i : Choices n k,
        w (typeOf x-onSet x i.val) / size k (typeRank (onSet x i.val)) :=
      sum_congr rfl fun i _ ↦ single i
    _ = ∑ i ∈ s, w (typeOf x-onSet x i) / size k (typeRank (onSet x i)) :=
      (sum_subtype s (p := fun i : Finset (Fin n) ↦ i ∈ s) (fun _ ↦ Iff.rfl)
        (fun i ↦ w (typeOf x-onSet x i) / size k (typeRank (onSet x i)))).symm
    _ = _ := sum_by_type x (fun u ↦ w (typeOf x-u) / size k (typeRank u))

private theorem sum_typePrice {n k : ℕ} (w : Counts → ℝ) (B : Finset (Word n)) :
    ∑ x ∈ B, typePrice k w (typeOf x) =
      ∑ i : Choices n k, ∑ x ∈ B, FibrePrices.price (blocks i) (fun y ↦ w (typeOf y)) x := by
  simp_rw [← price_sum]
  rw [sum_comm]

private theorem faceCost {n k : ℕ} (w : Counts → ℝ) :
    (∑ _i : Choices n k, ∑ y : Word (n-k), w (typeOf y)) =
      n.choose k * ∑ y : Word (n-k), w (typeOf y) := by
  simp [Choices, card_powersetCard]

/-- The total price charged to a separated labelled family is bounded by the
cost of the normalized-chain measures on its coordinate faces. -/
theorem typePrice_le_cost {n k : ℕ} (w : Counts → ℝ) (nonneg : ∀ t, 0 ≤ w t)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    ∑ x ∈ B, typePrice k w (typeOf x) ≤ n.choose k * ∑ y : Word (n-k), w (typeOf y) := by
  rw [sum_typePrice, ← faceCost]
  exact sum_le_sum fun i _ ↦ FibrePrices.upper (blocks i) _ (fun y ↦ nonneg _) B sep

/-- Every phase exhausts each face measure, so its charge is the exact cost. -/
theorem typePrice_family_cost {n k : ℕ} (w : Counts → ℝ) (r : Phase k) :
    ∑ x ∈ family n k r, typePrice k w (typeOf x) =
      n.choose k * ∑ y : Word (n-k), w (typeOf y) := by
  rw [sum_typePrice, ← faceCost]
  exact sum_congr rfl fun i _ ↦ FibrePrices.exact_on_residue (blocks i) _ r

theorem typePrice_le_family {n k : ℕ} (w : Counts → ℝ) (nonneg : ∀ t, 0 ≤ w t) (r : Phase k)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    ∑ x ∈ B, typePrice k w (typeOf x) ≤ ∑ x ∈ family n k r, typePrice k w (typeOf x) :=
  (typePrice_le_cost w nonneg B sep).trans_eq (typePrice_family_cost w r).symm

/-- Every subset of coordinates supplies its LYM inequality. Once the four
digit-count rows meet these price comparisons, the selected residue is the
unique maximum among all separated families. -/
theorem strict_by_type {n k : ℕ} (w : Counts → ℝ) (positive : ∀ v, 0 ≤ w v) (r : Phase k)
    (under : ∀ t ∈ profiles n, (typeRank t : Phase k) = r → typePrice k w t ≤ 1)
    (outside : ∀ t ∈ profiles n, (typeRank t : Phase k) ≠ r → 1 < typePrice k w t)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    B = family n k r ∨ B.card < (family n k r).card := by
  have ht (x : Word n) : typeOf x ∈ profiles n := by
    have eq : onSet x univ = typeOf x := rfl
    have hh := onSet_mem x univ
    rw [eq,card_univ,Fintype.card_fin] at hh
    exact hh
  apply FibrePrices.strict_certificate (fun s : Choices n k ↦ blocks s)
    (fun _ y ↦ w (typeOf y)) (fun _ y ↦ positive _) r _ _ B sep
  · intro x h
    rw [price_sum]
    apply under _ (ht x)
    simpa only [rank_type, phase] using (mem_family.mp h)
  · intro x h
    rw [price_sum]
    apply outside _ (ht x)
    simpa only [rank_type, phase] using (mt mem_family.mpr h)

/-- Convert total exterior mass to the per-word weight in each coordinate fibre. -/
def wordWeight (n k den : ℕ) (z : Counts → ℕ) (v : Counts) : ℝ :=
  z v / ((n.choose k : ℝ) * Nat.multinomial univ v * den)

theorem wordWeight_nonneg (n k den : ℕ) (z : Counts → ℕ) (v : Counts) :
    0 ≤ wordWeight n k den z v := by unfold wordWeight; positivity

/-- Convolution normalization. Here `recip u` is a common multiple of all
active rank widths divided by the width at the active type `u`. -/
theorem price_normalization {n k den common : ℕ} (hkn : k ≤ n) (hden : 0 < den)
    (hcommon : 0 < common) (z recip : Counts → ℕ)
    (width : ∀ u ∈ profiles k, (recip u : ℝ) * size k (typeRank u) = common)
    {t : Counts} (ht : t ∈ profiles n) :
    typePrice k (wordWeight n k den z) t * (Nat.multinomial univ t * den * common : ℕ) =
      (∑ u ∈ profiles k, if u ≤ t then
        Nat.multinomial univ u * recip u * z (t-u) else 0 : ℕ) := by
  classical
  rw [typePrice,sum_mul,Nat.cast_sum]
  apply sum_congr rfl
  intro u hu
  split_ifs with le
  · let C : ℝ := n.choose k
    let M (v : Counts) : ℝ := Nat.multinomial univ v
    let D : ℝ := den
    let L : ℝ := common
    let W : ℝ := size k (typeRank u)
    let P : ℝ := ∏ i, ((t i).choose (u i) : ℝ)
    let Z : ℝ := z (t-u)
    let R : ℝ := recip u
    have hC : C ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'
    have hD : D ≠ 0 := (Nat.cast_pos.mpr hden).ne'
    have hM : M (t-u) ≠ 0 := (Nat.cast_pos.mpr (Nat.multinomial_pos ..)).ne'
    have hL : L ≠ 0 := (Nat.cast_pos.mpr hcommon).ne'
    have hR : R * W = L := width u hu
    have hW : W ≠ 0 := fun h ↦ hL (by rw [← hR,h,mul_zero])
    have hP : P * M t = C * M u * M (t-u) := by
      dsimp [P,M,C]
      exact_mod_cast choose_multinomial (mem_filter.mp ht).2 (mem_filter.mp hu).2 le
    push_cast
    change P * (Z / (C * M (t-u) * D) / W) * (M t * D * L) = M u * R * Z
    field_simp [hC,hD,hM,hW]
    rw [← hR]
    linear_combination hP * Z * R * W
  · obtain ⟨i, hi⟩ : ∃ i, t i < u i := by simpa only [Pi.le_def, not_forall, not_le] using le
    have h0 : ∏ d, ((t d).choose (u d) : ℝ) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
    rw [h0]; simp

end

end WeightedChains.DThree.FibreTypes
