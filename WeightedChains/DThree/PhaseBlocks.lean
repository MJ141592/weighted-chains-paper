import WeightedChains.DThree.PathPolynomial.Fractional

/-! A path cover uniform within each residue gives a weighted inequality on
every separated section. The two section inequalities combine by assignment
duality. This module also records the numerical contraction threshold for
separation three. -/

namespace WeightedChains.DThree.PhaseBlocks

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section

/-- Weighted double counting for a cover by cliques of any sizes. -/
theorem incidence_bound {n : ℕ} (p : Finset (Word n) → ℝ) (pos : ∀ T, 0 ≤ p T)
    (B : Finset (Word n)) (hits : ∀ T, 0 < p T → (T.filter (· ∈ B)).card ≤ 1) :
    (∑ x ∈ B, ∑ T : Finset (Word n), if x ∈ T then p T else 0) ≤ ∑ T, p T ∧
    ((∑ x ∈ B, ∑ T : Finset (Word n), if x ∈ T then p T else 0) = ∑ T, p T →
      ∀ T, 0 < p T → (T.filter (· ∈ B)).card = 1) := by
  classical
  have exchange : (∑ x ∈ B, ∑ T : Finset (Word n), if x ∈ T then p T else 0) =
      ∑ T, p T * ((T.filter (· ∈ B)).card : ℝ) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro T _
    have same : B.filter (· ∈ T) = T.filter (· ∈ B) := by ext x; simp [and_comm]
    rw [← same]
    have inter : B ∩ T = B.filter (· ∈ T) := by ext x; simp
    simp [mul_comm,inter]
  have le (T : Finset (Word n)) (_ : T ∈ univ) :
      p T * ((T.filter (· ∈ B)).card : ℝ) ≤ p T := by
    rcases (pos T).eq_or_lt with h | h
    · simp [← h]
    have hn := hits T h
    have hr : ((T.filter (· ∈ B)).card : ℝ) ≤ 1 := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left hr h.le).trans_eq (mul_one _)
  rw [exchange]
  refine ⟨sum_le_sum le, fun eq T hp ↦ ?_⟩
  have h := (sum_eq_sum_iff_of_le le).mp eq T (mem_univ _)
  have hv : ((T.filter (· ∈ B)).card : ℝ) = 1 := by nlinarith
  exact_mod_cast hv

/-- The average of the path inequalities. The equality statement keeps track
of every path with positive probability, including different labelled paths. -/
theorem cover_inequality {n k : ℕ} (p : Finset (Word n) → ℝ)
    (pos : ∀ T, 0 ≤ p T) (unit : ∑ T, p T = 1)
    (good : ∀ T, 0 < p T → Test k T)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    (∑ x ∈ B, ∑ T : Finset (Word n), if x ∈ T then p T else 0) ≤ 1 ∧
    ((∑ x ∈ B, ∑ T : Finset (Word n), if x ∈ T then p T else 0) = 1 →
      ∀ T, 0 < p T → (T.filter (· ∈ B)).card = 1) := by
  simpa only [unit] using incidence_bound p pos B (fun T h ↦ (good T h).card_separated sep)

/-- Equality in the assignment bound saturates every row of positive price. -/
theorem two_block_with_rows {a b n k : ℕ} (split : Blocks a b n)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (f : Word a → ℝ) (g : Word b → ℝ)
    (left : ∀ S : Finset (Word a), KSeparated (S : Set (Word a)) k → ∑ x ∈ S, f x ≤ 1)
    (right : ∀ S : Finset (Word b), KSeparated (S : Set (Word b)) k → ∑ y ∈ S, g y ≤ 1)
    (u : Word a → ℝ) (v : Word b → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (price : ∀ x y, 1 ≤ u x * g y + v y * f x) :
    (B.card : ℝ) ≤ ∑ x, u x + ∑ y, v y ∧
      ((B.card : ℝ) = ∑ x, u x + ∑ y, v y → ∀ x, 0 < u x →
        ∑ y ∈ univ.filter (fun y ↦ split.equiv (x,y) ∈ B), g y = 1) := by
  classical
  let S (x : Word a) := univ.filter (fun y : Word b ↦ split.equiv (x,y) ∈ B)
  let T (y : Word b) := univ.filter (fun x : Word a ↦ split.equiv (x,y) ∈ B)
  have row (x) := right (S x) (by
    intro y z hy hz hyz hne
    have e := sep (mem_filter.mp hy).2 (mem_filter.mp hz).2
      ((split.le_iff ..).mpr ⟨le_rfl,hyz⟩) (fun h ↦ hne (Prod.mk.inj (split.equiv.injective h)).2)
    simpa only [split.dist_eq,dist_self,zero_add] using e)
  have col (y) := left (T y) (by
    intro x z hx hz hxz hne
    have e := sep (mem_filter.mp hx).2 (mem_filter.mp hz).2
      ((split.le_iff ..).mpr ⟨hxz,le_rfl⟩) (fun h ↦ hne (Prod.mk.inj (split.equiv.injective h)).1)
    simpa only [split.dist_eq,dist_self,add_zero] using e)
  have count : (B.card : ℝ) = ∑ x, ∑ y ∈ S x, (1:ℝ) := by
    have h : (B.card : ℝ) = ∑ z : Word n, mark (· ∈ B) z := by
      simpa using (sum_mark univ (p := (· ∈ B))).symm
    rw [h, split.sum_eq]
    simp [S,mark]
  have cost : (B.card : ℝ) ≤
      (∑ x, u x * ∑ y ∈ S x, g y) + ∑ y, v y * ∑ x ∈ T y, f x := by
    rw [count]
    calc
      _ ≤ ∑ x, ∑ y ∈ S x, (u x * g y + v y * f x) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ price x y
      _ = (∑ x, u x * ∑ y ∈ S x, g y) + ∑ y, v y * ∑ x ∈ T y, f x := by
        simp only [sum_add_distrib,mul_sum]
        congr 1
        simp only [S,T,sum_filter]
        rw [sum_comm]
  have hr (x) (_ : x ∈ univ) : u x * ∑ y ∈ S x, g y ≤ u x :=
    (mul_le_mul_of_nonneg_left (row x) (hu x)).trans_eq (mul_one _)
  have hc : (∑ y, v y * ∑ x ∈ T y, f x) ≤ ∑ y, v y :=
    sum_le_sum fun y _ ↦ (mul_le_mul_of_nonneg_left (col y) (hv y)).trans_eq (mul_one _)
  refine ⟨cost.trans (add_le_add (sum_le_sum hr) hc),fun eq x hx ↦ ?_⟩
  have same : (∑ x, u x * ∑ y ∈ S x, g y) = ∑ x, u x := by
    linarith [sum_le_sum hr]
  have hit := (sum_eq_sum_iff_of_le hr).mp same x (mem_univ _)
  change ∑ y ∈ S x, g y = 1
  exact (mul_left_cancel₀ hx.ne' (hit.trans (mul_one _).symm))

/-- If both coordinate sections satisfy a weighted packing bound, any feasible
pair of assignment prices gives a bound on the original labelled family. -/
theorem two_block_bound {a b n k : ℕ} (split : Blocks a b n)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (f : Word a → ℝ) (g : Word b → ℝ)
    (left : ∀ S : Finset (Word a), KSeparated (S : Set (Word a)) k → ∑ x ∈ S, f x ≤ 1)
    (right : ∀ S : Finset (Word b), KSeparated (S : Set (Word b)) k → ∑ y ∈ S, g y ≤ 1)
    (u : Word a → ℝ) (v : Word b → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (price : ∀ x y, 1 ≤ u x * g y + v y * f x) :
    (B.card : ℝ) ≤ ∑ x, u x + ∑ y, v y := by
  exact (two_block_with_rows split B sep f g left right u v hu hv price).1

/-- Assignment prices for two rank profiles listed in increasing order. -/
private def rowPrice (p q : ℕ → ℝ) : ℕ → ℝ
  | 0 => p 0 * q 0
  | i+1 => rowPrice p q i + (p (i+1)-p i) * q i

private def columnPrice (p q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => columnPrice p q i + p (i+1) * (q (i+1)-q i)

private theorem price_properties {p q : ℕ → ℝ} (hp : Monotone p) (hq : Monotone q)
    (p₀ : ∀ i, 0 ≤ p i) (q₀ : ∀ i, 0 ≤ q i) :
    (∀ i, 0 ≤ rowPrice p q i ∧ 0 ≤ columnPrice p q i) ∧
    (∀ i, rowPrice p q i + columnPrice p q i = p i * q i) ∧
    (∀ i j, p i * q j ≤ rowPrice p q i + columnPrice p q j) := by
  have diag (i) : rowPrice p q i + columnPrice p q i = p i * q i := by
    induction i with
    | zero => simp [rowPrice,columnPrice]
    | succ i ih =>
      simp only [rowPrice,columnPrice]
      linarith
  refine ⟨?_,diag,?_⟩
  · intro i
    induction i with
    | zero => exact ⟨mul_nonneg (p₀ _) (q₀ _),le_rfl⟩
    | succ i ih =>
      exact ⟨add_nonneg ih.1 (mul_nonneg (sub_nonneg.mpr (hp (Nat.le_succ _))) (q₀ _)),
        add_nonneg ih.2 (mul_nonneg (p₀ _) (sub_nonneg.mpr (hq (Nat.le_succ _))))⟩
  · intro i j
    rcases le_total i j with h | h
    · induction j, h using Nat.le_induction with
      | base => exact (diag i).symm.le
      | succ j hij ih =>
        simp only [columnPrice]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hp (hij.trans (Nat.le_succ j))))
          (sub_nonneg.mpr (hq (Nat.le_succ j)))]
    · induction i, h using Nat.le_induction with
      | base => exact (diag j).symm.le
      | succ i hji ih =>
        simp only [rowPrice]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hp (Nat.le_succ i))) (sub_nonneg.mpr (hq hji))]

private theorem sum_prices {α : Type*} [Fintype α] {m : ℕ}
    (idx : α → Fin m) (p u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (counts : ∀ i : Fin m, ((univ.filter (idx · = i)).card : ℝ) = p i) :
    ∑ x, u (idx x) / p (idx x) ≤ ∑ i : Fin m, u i := by
  classical
  calc
    _ = ∑ i : Fin m, ∑ x : α, if idx x = i then u i / p i else 0 := by
      rw [sum_comm]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter]
      simp only [sum_const,nsmul_eq_mul,counts]
      by_cases h : p i = 0
      · simpa [h] using hu i
      · exact le_of_eq (by field_simp)

/-- The two-block rearrangement bound on actual labelled families. The class
 sizes may vanish. The maps to indices list the two profiles in a common
 increasing order. Uniform path marginals supply the two section hypotheses. -/
theorem ordered_block_with_rows {a b n k m : ℕ} (split : Blocks a b n)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (iA : Word a → Fin m) (iB : Word b → Fin m) (p q : ℕ → ℝ)
    (hp : Monotone p) (hq : Monotone q) (p₀ : ∀ i, 0 ≤ p i) (q₀ : ∀ i, 0 ≤ q i)
    (countA : ∀ i : Fin m, ((univ.filter (iA · = i)).card : ℝ) = p i)
    (countB : ∀ i : Fin m, ((univ.filter (iB · = i)).card : ℝ) = q i)
    (left : ∀ S : Finset (Word a), KSeparated (S : Set (Word a)) k →
      ∑ x ∈ S, 1 / p (iA x) ≤ 1)
    (right : ∀ S : Finset (Word b), KSeparated (S : Set (Word b)) k →
      ∑ y ∈ S, 1 / q (iB y) ≤ 1) :
    (B.card : ℝ) ≤ ∑ i : Fin m, p i * q i ∧
      (0 < q 0 → (B.card : ℝ) = ∑ i : Fin m, p i * q i → ∀ x,
        ∑ y ∈ univ.filter (fun y ↦ split.equiv (x,y) ∈ B), 1 / q (iB y) = 1) := by
  classical
  obtain ⟨nonneg,diag,prices⟩ := price_properties hp hq p₀ q₀
  have positive {α : Type} [Fintype α] (idx : α → Fin m) (r : ℕ → ℝ)
      (counts : ∀ i : Fin m, ((univ.filter (idx · = i)).card : ℝ) = r i)
      (x : α) : 0 < r (idx x) := by
    rw [← counts]
    exact_mod_cast card_pos.mpr ⟨x,by simp⟩
  have price : ∀ x y, 1 ≤ rowPrice p q (iA x) / p (iA x) * (1 / q (iB y)) +
      columnPrice p q (iB y) / q (iB y) * (1 / p (iA x)) := by
    intro x y
    have hx := positive iA p countA x
    have hy := positive iB q countB y
    calc
      (1:ℝ) ≤ (rowPrice p q (iA x) + columnPrice p q (iB y)) / (p (iA x) * q (iB y)) :=
        (one_le_div₀ (mul_pos hx hy)).mpr (prices _ _)
      _ = _ := by field_simp
  obtain ⟨bound,rows⟩ := two_block_with_rows split B sep _ _ left right _ _
    (fun x ↦ div_nonneg (nonneg _).1 (p₀ _)) (fun y ↦ div_nonneg (nonneg _).2 (q₀ _)) price
  have dual : ((∑ x, rowPrice p q (iA x) / p (iA x)) + ∑ y, columnPrice p q (iB y) / q (iB y)) ≤
      ∑ i : Fin m, p i * q i := by
    calc
      _ ≤ (∑ i : Fin m, rowPrice p q i) + ∑ i : Fin m, columnPrice p q i :=
        add_le_add (sum_prices iA p _ (fun i ↦ (nonneg i).1) countA)
          (sum_prices iB q _ (fun i ↦ (nonneg i).2) countB)
      _ = _ := by simp only [← sum_add_distrib, diag]
  refine ⟨bound.trans dual,fun hqpos exact_card x ↦ ?_⟩
  have lower (i : ℕ) : p i*q 0 ≤ rowPrice p q i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [rowPrice]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hp (Nat.le_succ i))) (sub_nonneg.mpr (hq (Nat.zero_le i)))]
  have hp' := positive iA p countA x
  exact rows (le_antisymm bound (dual.trans_eq exact_card.symm)) x
    (div_pos ((mul_pos hp' hqpos).trans_le (lower _)) hp')

/-- The two-block rearrangement bound on actual labelled families. The class
 sizes may vanish. The maps to indices list the two profiles in a common
 increasing order. Uniform path marginals supply the two section hypotheses. -/
theorem ordered_block_bound {a b n k m : ℕ} (split : Blocks a b n)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (iA : Word a → Fin m) (iB : Word b → Fin m) (p q : ℕ → ℝ)
    (hp : Monotone p) (hq : Monotone q) (p₀ : ∀ i, 0 ≤ p i) (q₀ : ∀ i, 0 ≤ q i)
    (countA : ∀ i : Fin m, ((univ.filter (iA · = i)).card : ℝ) = p i)
    (countB : ∀ i : Fin m, ((univ.filter (iB · = i)).card : ℝ) = q i)
    (left : ∀ S : Finset (Word a), KSeparated (S : Set (Word a)) k →
      ∑ x ∈ S, 1 / p (iA x) ≤ 1)
    (right : ∀ S : Finset (Word b), KSeparated (S : Set (Word b)) k →
      ∑ y ∈ S, 1 / q (iB y) ≤ 1) :
    (B.card : ℝ) ≤ ∑ i : Fin m, p i * q i := by
  exact (ordered_block_with_rows split B sep iA iB p q hp hq p₀ q₀ countA countB left right).1

/-- When consecutive suffix columns choose distinct prefix ranks, the short
cross-column comparisons force the reverse cyclic order. -/
theorem reversed_cycle {M : ℕ} (hM : 7 ≤ M) (p : ZMod M ≃ Fin M)
    (rise : ∀ j (d : ℕ), 1 ≤ d → d ≤ 3 → (p j).val < (p (j+d)).val →
      (p j).val + (M-3) ≤ (p (j+d)).val) :
    ∃ s : ZMod M, (p s).val = 0 ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ M → (p (s+t)).val = M-t := by
  let q (j : ZMod M) (t : ℕ) := (p (j+t)).val
  have distinct (j : ZMod M) (a b : ℕ) (ha : a < M) (hb : b < M) (hne : a ≠ b) :
      q j a ≠ q j b := by
    intro eq
    have e : (a : ZMod M) = b := add_left_cancel (p.injective (Fin.ext eq))
    have h := (ZMod.natCast_eq_natCast_iff ..).mp e
    exact hne (by simpa [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h)
  let base := p.symm ⟨3,by omega⟩
  have hbase : (p base).val = 3 := by simp [base]
  have small (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 3) : q base d < 3 := by
    have hn := distinct base 0 d (by omega) (by omega) (by omega)
    have hr := rise base d hd hd'
    have ht := (p (base+d)).isLt
    simp only [q,Nat.cast_zero,add_zero,hbase] at hn ⊢
    omega
  have pair (a : ℕ) (ha : 1 ≤ a) (hb : a+1 ≤ 3) : q base (a+1) < q base a := by
    have hs := small a ha (by omega)
    have ht := small (a+1) (by omega) hb
    have hn := distinct base a (a+1) (by omega) (by omega) (by omega)
    have hr := rise (base+a) 1 (by omega) (by omega)
    simp only [q,Nat.cast_add,Nat.cast_one,add_assoc] at hs ht hn hr ⊢
    omega
  have order : q base 1 = 2 ∧ q base 2 = 1 ∧ q base 3 = 0 := by
    have h := small 1 (by omega) (by omega)
    have h' : q base 2 < q base 1 := pair 1 (by omega) (by omega)
    have h'' : q base 3 < q base 2 := pair 2 (by omega) (by omega)
    omega
  have decreasing (j : ZMod M) (positive : 0 < (p j).val) : (p (j+1)).val < (p j).val := by
    have following (a : ℕ) (h : (p j).val = q base a) : (p (j+1)).val = q base (a+1) := by
      have e : j = base+a := p.injective (Fin.ext h)
      simp [q,e,add_assoc]
    by_cases h₁ : (p j).val = 1
    · have e := following 2 (h₁.trans order.2.1.symm)
      change (p (j+1)).val = q base 3 at e
      omega
    by_cases h₂ : (p j).val = 2
    · have e := following 1 (h₂.trans order.1.symm)
      change (p (j+1)).val = q base 2 at e
      omega
    have hn := distinct j 0 1 (by omega) (by omega) (by omega)
    have hr := rise j 1 (by omega) (by omega)
    have ht := (p (j+1)).isLt
    simp only [q,Nat.cast_zero,Nat.cast_one,add_zero] at hn hr
    omega
  let s := base+(3 : ZMod M)
  have zero : (p s).val = 0 := by simpa [q,s] using order.2.2
  let f (t : ℕ) := q s t + t
  have step (t : ℕ) (ht : 1 ≤ t) (h : t < M) : f (t+1) ≤ f t := by
    have hn := distinct s 0 t (by omega) h (by omega)
    simp only [q,Nat.cast_zero,add_zero,zero] at hn
    have hd := decreasing (s+t) (by omega)
    simp only [f,q,Nat.cast_add,Nat.cast_one,add_assoc] at hd ⊢
    omega
  have along (i d : ℕ) (hi : 1 ≤ i) (hd : i+d ≤ M) : f (i+d) ≤ f i := by
    induction d with
    | zero => simp
    | succ d ih => exact (step (i+d) (by omega) (by omega)).trans (ih (by omega))
  refine ⟨s,zero,fun t ht ht' ↦ ?_⟩
  have left := along 1 (t-1) (by omega) (by omega)
  have right := along t (M-t) ht (by omega)
  rw [show 1+(t-1)=t by omega] at left
  rw [show t+(M-t)=M by omega] at right
  have high : f 1 ≤ M := by have := (p (s+(1:ℕ))).isLt; dsimp [f,q]; omega
  have low : f M = M := by simp [f,q,zero]
  have e : f t = M := by omega
  dsimp [f,q] at e
  omega

private theorem decay {s : ℕ} (hs : 2 ≤ s) :
    16384 * (33*((s:ℝ)+1)) * (1/1500:ℝ)^s < 1 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h : (33*((t:ℝ)+1+1))*(1/1500) ≤ 33*(t+1) := by
      have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
      linarith
    rw [Nat.cast_succ,pow_succ]
    calc
      _ = 16384*((33*((t:ℝ)+1+1))*(1/1500))*(1/1500)^t := by ring
      _ ≤ 16384*(33*((t:ℝ)+1))*(1/1500)^t := by gcongr
      _ < 1 := ih

/-- The single dimension-33 certificate suffices for all n from 70 onward. -/
theorem three_of_block (C : FractionalBlock 3 33 (1/1500:ℝ)) {n : ℕ} (hn : 70 ≤ n)
    (B : Finset (Word n)) (hB : KSeparated (B : Set (Word n)) 3) :
    B.card ≤ (lowerResidueFinset n 3 3).card ∧
      (B.card = (lowerResidueFinset n 3 3).card ↔
        B = lowerResidueFinset n 3 3 ∨ B = upperResidueFinset n 3 3) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = 3+(m+1) := ⟨n-4,by omega⟩
  let s := m/33
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hu : (m:ℝ)+1 ≤ 33*((s:ℝ)+1) := by
    exact_mod_cast (show m+1 ≤ 33*(s+1) by dsimp [s]; omega)
  obtain ⟨S,hS,hsize⟩ := exists_small_tests 3
  have hsize' : (S.card : ℝ) ≤ 256 := by exact_mod_cast hsize
  apply cardinality_and_uniqueness_of_residues (by omega) (by omega) B
  apply eq_residue_of_contraction (by omega) (by positivity : (0:ℝ) ≤ (1/1500)^s)
    (C.contracts s (n := m) (by dsimp [s]; omega)) hS _ B hB
  calc
    _ ≤ (4:ℝ)^(3-1:ℕ)*4*(33*((s:ℝ)+1))*256*(1/1500)^s := by
      gcongr
    _ = 16384*(33*((s:ℝ)+1))*(1/1500)^s := by ring
    _ < 1 := decay hs

end
end WeightedChains.DThree.PhaseBlocks
