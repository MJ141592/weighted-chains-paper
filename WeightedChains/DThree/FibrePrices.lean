import WeightedChains.DThree.Diagonal.Band
import WeightedChains.DThree.SectionPhases

/-! Soundness of positive weighted rank inequalities on arbitrary coordinate
fibres, including strict comparisons completed by singletons. -/
namespace WeightedChains.DThree.FibrePrices

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Diagonal Finset
noncomputable section

variable {n k b : ℕ}

/-- Pointwise coverage supplied by one orientation and its exterior weights. -/
def price (F : Blocks k b n) (w : Word b → ℝ) (x : Word n) : ℝ :=
  w (F.equiv.symm x).2 / size k (rank (F.equiv.symm x).1)

private theorem slice_sum (F : Blocks k b n) (w : Word b → ℝ) (B : Finset (Word n)) :
    ∑ x ∈ B, price F w x = ∑ y, w y * ∑ u ∈ univ.filter (fun u ↦ F.equiv (u,y) ∈ B),
      (1:ℝ)/size k (rank u) := by
  classical
  calc
    _ = ∑ x, if x ∈ B then price F w x else 0 := by simp
    _ = _ := by
      rw [F.sum_eq, sum_comm]
      apply sum_congr rfl
      intro y _
      rw [mul_sum,sum_filter]
      apply sum_congr rfl
      intro u _
      by_cases mem : F.equiv (u,y) ∈ B <;> simp [price,mem,div_eq_mul_inv]

theorem upper (F : Blocks k b n) (w : Word b → ℝ) (pos : ∀ y, 0 ≤ w y)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    ∑ x ∈ B, price F w x ≤ ∑ y, w y := by
  rw [slice_sum]
  apply sum_le_sum
  intro y _
  apply mul_le_of_le_one_right (pos y)
  apply lym
  intro u hu v hv uv
  by_contra ne
  have z := sep (mem_filter.mp hu).2 (mem_filter.mp hv).2
    ((F.le_iff ..).mpr ⟨uv,le_rfl⟩)
    (fun eq ↦ ne (congrArg Prod.fst (F.equiv.injective eq)))
  rw [F.dist_eq,Eventual.dist_self,add_zero] at z
  exact (SectionPhases.dist_le u v).not_gt z

private theorem active_rank (F : Blocks k b n) (y : Word b) (r : Phase k) (u : Word k) :
    F.equiv (u,y) ∈ family n k r ↔ rank u = (r-phase k y).val := by
  have small : rank u < 3*k+1 := by have := rank_le u; omega
  rw [mem_family,phase,F.rank_eq,Nat.cast_add,← eq_sub_iff_add_eq]
  constructor
  · intro eq
    have := congrArg ZMod.val eq
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt small,phase] using this
  · intro eq
    rw [eq,ZMod.natCast_zmod_val]; rfl

theorem exact_on_residue (F : Blocks k b n) (w : Word b → ℝ) (r : Phase k) :
    ∑ x ∈ family n k r, price F w x = ∑ y, w y := by
  rw [slice_sum]
  apply sum_congr rfl
  intro y _
  let t := (r-phase k y).val
  have bound := ZMod.val_lt (r-phase k y)
  have pos := size_pos (show t ≤ 3*k by dsimp [t]; omega)
  have eq : ∑ u ∈ univ.filter (fun u ↦ F.equiv (u,y) ∈ family n k r),
      (1:ℝ)/size k (rank u) = 1 := by
    simp only [active_rank]
    change ∑ u ∈ univ.filter (fun u : Word k ↦ rank u = t), (1:ℝ)/size k (rank u) = 1
    have hits : ∑ u : Word k, (if rank u = t then (1:ℝ) else 0) = size k t := by
      simp only [size,total,Int.natCast_inj]
    rw [sum_filter]
    calc
      _ = (∑ u : Word k, (if rank u = t then (1:ℝ) else 0)) / size k t := by
        rw [Finset.sum_div]
        apply sum_congr rfl
        intro u _
        by_cases h : rank u = t <;> simp [h]
      _ = 1 := by rw [hits,div_self pos.ne']
  rw [eq,mul_one]

/-- Strict outside coverage and weak inside coverage suffice without
solving exact interpolation equations on the target residue. -/
theorem strict_certificate {ι : Type*} [Fintype ι] (F : ι → Blocks k b n)
    (w : ι → Word b → ℝ) (positive : ∀ i y, 0 ≤ w i y) (r : Phase k)
    (under : ∀ x ∈ family n k r, ∑ i, price (F i) (w i) x ≤ 1)
    (outside : ∀ x ∉ family n k r, 1 < ∑ i, price (F i) (w i) x)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    B = family n k r ∨ B.card < (family n k r).card := by
  classical
  let A := family n k r
  let H := fun x ↦ ∑ i, price (F i) (w i) x
  have dual : ∑ x ∈ B, H x ≤ ∑ x ∈ A, H x := by
    dsimp [H]
    rw [sum_comm, sum_comm (s := A)]
    exact sum_le_sum fun i _ ↦ (upper (F i) (w i) (positive i) B sep).trans_eq
      (exact_on_residue (F i) (w i) r).symm
  by_cases eq : B=A
  · exact Or.inl eq
  right
  by_cases sub : B ⊆ A
  · exact card_lt_card (ssubset_of_subset_of_ne sub eq)
  have occupied : (B \ A).Nonempty := sdiff_nonempty.mpr sub
  have forced : ((B \ A).card : ℝ) < ∑ x ∈ B \ A, H x := by
    simpa using sum_lt_sum_of_nonempty occupied (fun x hx ↦ outside x (mem_sdiff.mp hx).2)
  have budget : (∑ x ∈ A \ B, H x) ≤ ((A \ B).card : ℝ) := by
    simpa using sum_le_sum (s := A \ B) (fun x hx ↦ under x (mem_sdiff.mp hx).1)
  have d₁ := sum_sdiff (f := H) (inter_subset_left (s₁ := B) (s₂ := A))
  have d₂ := sum_sdiff (f := H) (inter_subset_left (s₁ := A) (s₂ := B))
  have cut (s t : Finset (Word n)) : s \ (s ∩ t) = s \ t := by
    ext u; simp
  rw [cut] at d₁ d₂
  rw [inter_comm] at d₂
  have loss : (B \ A).card < (A \ B).card := by exact_mod_cast (show ((B \ A).card : ℝ) < (A \ B).card by linarith)
  have e₁ := card_sdiff_add_card_inter B A
  have e₂ := card_sdiff_add_card_inter A B
  rw [inter_comm] at e₂
  change B.card < A.card
  omega

end
end WeightedChains.DThree.FibrePrices
