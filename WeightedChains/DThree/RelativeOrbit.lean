import WeightedChains.DThree.MaskExpansion
import WeightedChains.DThree.OrbitList
import WeightedChains.DThree.BandTransport

/-!
# Relative errors for lists of comparable types

Each long pair is given mask blocks and witnesses for the peak sites.
Witnesses are local objects. They do not refer to a selected family.
For each erased block all completions conflict with the same witnesses.
-/

namespace WeightedChains.DThree.RelativeOrbit
open WeightedChains.Cube Diagonal Finset LabelledOrbitBound BandTransport
open MaskExpansion PathSwitching OrbitMasks
open TriangleCoupling (WordConflict)
noncomputable section

variable {n k m : ℕ} {B : Finset (Word n)}

def Clique (k : ℕ) (S : Finset ℕ) (x : ℕ → Word n) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → WordConflict k (x i) (x j)

theorem miss (sep : KSeparated (B : Set (Word n)) k)
    {x y : Word n} {π : Perm n} (conf : WordConflict k x y)
    (hx : rotate π x ∈ B) (hy : rotate π y ∈ B) : False := by
  obtain ⟨ne,le|ge,dist⟩ := conf
  · have h := sep hx hy (fun i ↦ le (π i)) (fun e ↦ ne ((rotate π).injective e))
    rw [rotate_distance] at h
    omega
  · have h := sep hy hx (fun i ↦ ge (π i)) (fun e ↦ ne ((rotate π).injective e.symm))
    rw [rotate_distance, hammingDistance_comm] at h
    omega

/-- Count misses on a clique, before dividing by the order of the group. -/
theorem miss_count (sep : KSeparated (B : Set (Word n)) k)
    {S : Finset ℕ} {x : ℕ → Word n} (cx : Clique k S x) :
    (univ.filter fun π ↦ ∀ i ∈ S, rotate π (x i) ∉ B).card +
      ∑ i ∈ S, orbitSum B (x i) = Fintype.card (Perm n) := by
  classical
  have each (π : Perm n) : (if ∀ i ∈ S, rotate π (x i) ∉ B then 1 else 0 : ℕ) +
      (∑ i ∈ S, marks B π (x i)) = 1 := by
    rw [show (∑ i ∈ S, marks B π (x i)) =
        (S.filter fun i ↦ rotate π (x i) ∈ B).card by simp only [card_filter,marks]]
    split
    next h => simp [filter_eq_empty_iff.mpr h]
    next h =>
      push Not at h
      obtain ⟨i,hi,hx⟩ := h
      rw [zero_add]
      apply card_eq_one.mpr
      refine ⟨i,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hi,hx⟩,?_⟩⟩
      intro j hj
      obtain ⟨hj,hy⟩ := mem_filter.mp hj
      rcases lt_trichotomy j i with lt|eq|gt
      · exact (miss sep (cx _ hj _ hi lt) hy hx).elim
      · exact eq
      · exact (miss sep (cx _ hi _ hj gt) hx hy).elim
  rw [card_filter, show (∑ i ∈ S, orbitSum B (x i)) =
    ∑ π, ∑ i ∈ S, marks B π (x i) from sum_comm, ← sum_add_distrib]
  simp [each]

/-- The witness words can depend on the bits outside the block. -/
def Shields (k : ℕ) (C : Finset ℕ) (p : ℕ → Word n) (x y : Word n)
    (P : Plan m) (T : Cube m 1 → Perm n) : Prop :=
  ∀ J ∈ P.blocks, ∀ z : ↥(Jᶜ) → Fin 2, ∃ w : ℕ → Word n, Clique k C w ∧
    (∀ i ∈ C, typeOf (w i) = typeOf (p i)) ∧
    ∀ u, ProjectionEntropy.restriction Jᶜ u = z → ∀ i ∈ C,
      WordConflict k (rotate (T u) x) (w i) ∨ WordConflict k (rotate (T u) y) (w i)

def holes (B : Finset (Word n)) (C : Finset ℕ) (p : ℕ → Word n) : ℕ :=
  Fintype.card (Perm n) - ∑ i ∈ C, orbitSum B (p i)

theorem one_round (sep : KSeparated (B : Set (Word n)) k)
    {C : Finset ℕ} {p : ℕ → Word n} {x y : Word n}
    {P : Plan m} {T : Cube m 1 → Perm n} (wits : Shields k C p x y P T)
    (D : Finset (Perm n)) (sub : D ⊆ hits B x y)
    (apart : ∀ π u v, T u * π ∈ D → T v * π ∈ D → P.s ≤ hammingDistance u (reflect v)) :
    2^m * D.card ≤ P.factor * holes B C p := by
  apply P.count (fun u ↦ Equiv.mulLeft (T u)) D apart
  intro J hj z
  obtain ⟨w,cw,types,block⟩ := wits J hj z
  have bound := miss_count sep cw
  rw [sum_congr (s₁ := C) rfl (fun i hi ↦ orbitSum_same_type B (congrFun (types i hi)))] at bound
  unfold holes
  rw [← Nat.eq_sub_of_add_eq bound]
  apply card_le_card
  intro π hπ
  obtain ⟨u,hu,eq⟩ := mem_image.mp (mem_filter.mp hπ).2
  obtain ⟨hx,hy⟩ := (mem_filter.mp (sub (mem_filter.mp hu).2)).2
  refine mem_filter.mpr ⟨mem_univ _,fun i hi h ↦ ?_⟩
  rcases block u eq i hi with conf|conf
  · exact miss sep conf (π := π) hx h
  · exact miss sep conf (π := π) hy h

/-- A local certificate for one ordered pair. An actual conflict is free. -/
inductive Pair (k : ℕ) (C : Finset ℕ) (p : ℕ → Word n) (x y : Word n) (e : ℝ) : Prop
  | direct (conf : WordConflict k x y) : Pair k C p x y e
  | masks {P Q : Type} [Fintype P] [Fintype Q] (A : Arrangement x y P Q)
      (ne : x ≠ y) (plan : Plan (Fintype.card P))
      (budget : Fintype.card P + 2*(plan.s-1) ≤ k)
      (cheap : 2 * (plan.factor : ℝ) ≤ e * 2^Fintype.card P)
      (wits : ∀ r, Shields k C p x y plan (fun u ↦ A.roundPerm r (bits u))) :
      Pair k C p x y e

theorem Pair.bound {x y : Word n} {e : ℝ} {C : Finset ℕ} {p : ℕ → Word n}
    (test : Pair k C p x y e) (sep : KSeparated (B : Set (Word n)) k) (pos : 0 ≤ e) :
    ((hits B x y).card : ℝ) ≤ e * holes B C p := by
  classical
  cases test with
  | direct conf =>
    have empty : hits B x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro π h
      exact miss sep conf (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
    rw [empty,card_empty,Nat.cast_zero]
    positivity
  | @masks P Q _ _ A ne plan budget cheap wits =>
    let D (r : Round) := (hits B x y).filter fun π ↦
      ∀ u, missing u < plan.s → A.roundPerm r u * π ∉ hits B x y
    have single (r : Round) :
        2^Fintype.card P * (D r).card ≤ plan.factor * holes B C p := by
      apply one_round sep (wits r) _ (filter_subset _ _)
      intro π u v hu hv
      apply le_of_not_gt
      intro h
      let w (p : P) := bits v p ^^ bits u p
      have hw : missing w < plan.s := by
        simpa only [w, Bool.xor_comm (bits v _) (bits u _), missing_xor] using h
      apply (mem_filter.mp hu).2 w hw
      rw [← mul_assoc, ← A.roundPerm_xor, show (fun p ↦ w p ^^ bits u p) = bits v by
        funext p; unfold w; cases bits (P := P) v p <;> cases bits (P := P) u p <;> rfl]
      exact (mem_filter.mp hv).1
    have cover : hits B x y ⊆ D .one ∪ D .two := by
      intro π hπ
      by_contra h
      have bad (r : Round) (hm : π ∉ D r) :
          ∃ u, missing u < plan.s ∧ A.roundPerm r u * π ∈ hits B x y := by
        simp only [D,mem_filter,hπ,true_and] at hm
        push Not at hm
        exact hm
      obtain ⟨u,hu,hx⟩ := bad .one (fun h' ↦ h (mem_union_left _ h'))
      obtain ⟨v,hv,hy⟩ := bad .two (fun h' ↦ h (mem_union_right _ h'))
      apply A.mixed_conflict sep ne π u v _ (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.2
      have := A.omissions_le .one u
      have := A.omissions_le .two v
      unfold missing at hu hv
      omega
    have h : 2^Fintype.card P * (hits B x y).card ≤ 2 * plan.factor * holes B C p := by
      rw [two_mul plan.factor,add_mul]
      apply le_trans (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le ..)))
      rw [mul_add]
      exact Nat.add_le_add (single .one) (single .two)
    apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^Fintype.card P by positivity)).mp
    calc
      _ ≤ 2 * (plan.factor : ℝ) * holes B C p := by exact_mod_cast h
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm ((2:ℝ)^_)]
        exact mul_le_mul_of_nonneg_right cheap (Nat.cast_nonneg _)

/-- The peak indices are credited at full price. The other entries are
discounted according to the accumulated collision bound. -/
structure Row (n k : ℕ) where
  sites : Finset ℕ
  peaks : Finset ℕ
  word : ℕ → Word n
  sub : peaks ⊆ sites
  clique : Clique k peaks word
  error : ℝ
  slack : ℝ
  pos : 0 ≤ error
  nonneg : 0 ≤ slack
  budget : (((univ : Finset ↥sites).offDiag.card : ℕ) : ℝ) * error ≤ slack
  tests : ∀ i ∈ sites, ∀ j ∈ sites, i ≠ j →
    Pair k peaks word (word i) (word j) error ∨ Pair k peaks word (word j) (word i) error

namespace Row
variable (T : Row n k)

def charge (f : Word n → ℝ) : ℝ :=
  (∑ i ∈ T.peaks, f (T.word i)) +
  (∑ i ∈ T.sites \ T.peaks, f (T.word i)) / (1 + T.slack)

theorem relative (sep : KSeparated (B : Set (Word n)) k) :
    (∑ i ∈ T.sites \ T.peaks, (orbitSum B (T.word i) : ℝ)) ≤
      (1 + T.slack) * holes B T.peaks T.word := by
  let I := (univ : Finset ↥T.sites).offDiag
  have single (a : ↥T.sites × ↥T.sites) (ha : a ∈ I) :
      ((hits B (T.word a.1) (T.word a.2)).card : ℝ) ≤
        T.error * holes B T.peaks T.word := by
    have ne : a.1.val ≠ a.2.val := fun e ↦ (mem_offDiag.mp ha).2.2 (Subtype.ext e)
    rcases T.tests _ a.1.property _ a.2.property ne with l|r
    · exact l.bound sep T.pos
    · rw [show hits B (T.word a.1) (T.word a.2) = hits B (T.word a.2) (T.word a.1)
        by simp [hits,and_comm]]
      exact r.bound sep T.pos
  have h := sum_le_sum single
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at h
  have full := h.trans (mul_le_mul_of_nonneg_right T.budget (Nat.cast_nonneg _))
  have hitsum := OrbitList.sum_orbitSum_le B (fun i : ↥T.sites ↦ T.word i)
  have base : ∑ i ∈ T.sites, orbitSum B (T.word i) ≤ Fintype.card (Perm n) +
      ∑ a ∈ I, (hits B (T.word a.1) (T.word a.2)).card := by
    rw [← sum_attach T.sites (fun i ↦ orbitSum B (T.word i)), attach_eq_univ]
    exact hitsum
  have peaks := miss_count sep T.clique
  have enough : ∑ i ∈ T.peaks, orbitSum B (T.word i) ≤ Fintype.card (Perm n) :=
    by omega
  rw [← sum_sdiff T.sub] at base
  have hb := (Nat.cast_le (α := ℝ)).mpr base
  simp only [Nat.cast_add,Nat.cast_sum] at hb
  rw [add_mul, one_mul]
  apply le_trans _ (add_le_add le_rfl full)
  rw [holes, Nat.cast_sub enough, Nat.cast_sum]
  linarith only [hb]

theorem charge_le_one (sep : KSeparated (B : Set (Word n)) k) :
    T.charge (BandTransport.avg B) ≤ 1 := by
  have peaks := miss_count sep T.clique
  have enough : ∑ i ∈ T.peaks, orbitSum B (T.word i) ≤ Fintype.card (Perm n) := by omega
  have h := T.relative sep
  have pos : 0 < 1 + T.slack := by linarith [T.nonneg]
  have bound : (∑ i ∈ T.sites \ T.peaks, (orbitSum B (T.word i) : ℝ)) / (1+T.slack)
      ≤ holes B T.peaks T.word := (div_le_iff₀' pos).mpr h
  simp only [holes,Nat.cast_sub enough,Nat.cast_sum] at bound
  unfold charge BandTransport.avg
  rw [← sum_div, ← sum_div, div_right_comm, ← add_div,
    div_le_iff₀ (show 0 < (Fintype.card (Perm n) : ℝ) by positivity)]
  linarith only [bound]

end Row

end
end WeightedChains.DThree.RelativeOrbit
