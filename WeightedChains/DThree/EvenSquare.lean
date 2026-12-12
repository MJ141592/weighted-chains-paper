import WeightedChains.DThree.OrientedBonus

/-!
# Uniqueness at an even square from the original two cut systems

Only the actual support of the weights in the background average is
needed. In particular there is no check on tight cuts at an even square.
For odd squares the same argument bounds the number of words outside
both peaks relative to the omissions from each one separately.
-/
namespace WeightedChains.DThree.SquareCover
open WeightedChains.Cube Eventual Finset SparseCharge
noncomputable section
variable {n k : ℕ}

/-- The background mixture puts positive weight on each digit present
in the chosen alphabet. -/
def Oriented (n : ℕ) (τ : ℝ) (k : ℕ) (x : Word n) (e : ℝ) : Prop :=
  ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, Eligible x i → 0 < w i) ∧
    extra n τ (phase k x) w ≤ e

theorem Oriented.touch {τ e : ℝ} {x : Word n} (h : Oriented n τ k x e)
    (pos : 0 < τ) (small : e ≤ 0) (a : Fin 3) (ha : Eligible x a) :
    ∃ j : Fin 3, Peak n (phase k x - (a.val:Phase k) + (j.val:Phase k)) := by
  obtain ⟨w,nn,supp,le⟩ := h
  by_contra no
  have large : 0 < w a * bonus n τ (phase k x - (a.val:Phase k)) := by
    rw [bonus,if_neg no]
    exact mul_pos (supp a ha) pos
  apply (large.trans_le _).not_ge (le.trans small)
  apply single_le_sum _ (mem_univ a)
  intro i _
  apply mul_nonneg (nn i)
  unfold bonus
  split <;> linarith

namespace Cover
variable (C : Cover n k)

def Active : Prop := ∀ x, C.inner x → Oriented n C.τ k x (C.L.load x - C.ρ)

private theorem tight_inner (x : Word n) (le : C.G.load x + C.S.load x + C.L.load x ≤ 1) :
    C.inner x ∧ C.L.load x - C.ρ ≤ 0 := by
  have inside (h : C.inner x) : 1 ≤ C.C x ∧ 1-C.ρ-C.G.load x/C.C x ≤ C.S.load x ∧
      C.ρ ≤ C.L.load x := by
    obtain ⟨c,s,w,nn,total,l⟩ := C.inside x h
    exact ⟨c,s,(le_add_of_nonneg_right (extra_range C.pos.le _ _ nn total).1).trans l⟩
  have h := (combine (C.nonneg x) inside (C.gaussian x) (C.long x) (C.reserved x)).2 le
  obtain ⟨c,s,_⟩ := inside h
  exact ⟨h,by linarith [div_le_self (C.nonneg x).1 c]⟩

theorem outside_bound (active : C.Active) (hk : 3 ≤ k) (hn : 10000 ≤ n)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (large : (lowerResidueFinset n 3 k).card ≤ B.card)
    (r : Phase k) (peak : Peak n r) :
    5 * (B \ (lowerResidueFinset n 3 k ∪ upperResidueFinset n 3 k)).card ≤
      2 * (family n k r \ B).card := by
  rw [←family_lower,←family_upper]
  let X := B \ (family n k (lowerMiddleRank n 3) ∪ family n k (upperMiddleRank n 3))
  have off (x) (hx : x ∈ X) : ¬Peak n (phase k x) := by
    simpa only [mem_union,mem_family,Peak] using (mem_sdiff.mp hx).2
  apply steep_bound B sep r X
  · intro x hx
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h ↦ off x hx ?_⟩
    rwa [mem_family.mp h]
  intro x hx
  have pay : C.G.load x + C.S.load x + C.L.load x ≤ 1 := by
    by_contra! h
    have strict := sum_lt_sum (s := B) (fun y _ ↦ (C.total y).1) ⟨x,(mem_sdiff.mp hx).1,h⟩
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at strict
    have spend := (add_le_add (add_le_add (C.G.bound sep) (C.S.bound sep)) (C.L.bound sep)).trans C.cost
    exact (strict.trans_le spend).not_ge (Nat.cast_le.mpr large)
  obtain ⟨inner,tight⟩ := C.tight_inner x pay
  exact steep_of_touch hk hn x (off _ hx) ((active x inner).touch C.pos tight) r peak

theorem exact_even (active : C.Active) (hk : 3 ≤ k) (hn : 10000 ≤ n) (even : Even n)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔ B = lowerResidueFinset n 3 k) := by
  have same : upperResidueFinset n 3 k = lowerResidueFinset n 3 k := by
    obtain ⟨l,hl⟩ := even
    have eq : upperMiddleRank n 3 = lowerMiddleRank n 3 := by
      unfold upperMiddleRank lowerMiddleRank
      omega
    rw [←family_upper,eq,family_lower]
  by_cases large : (lowerResidueFinset n 3 k).card ≤ B.card
  · have h := C.outside_bound active hk hn sep large _ (Or.inl rfl)
    rw [family_lower,same,union_idempotent] at h
    let A := lowerResidueFinset n 3 k
    have one := card_sdiff_add_card_inter B A
    have two := card_sdiff_add_card_inter A B
    rw [inter_comm A] at two
    have sub : B ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by unfold A at *; omega))
    have eq := eq_of_subset_of_card_le sub large
    rw [show B = lowerResidueFinset n 3 k from eq]
    simp
  · exact ⟨le_of_not_ge large,⟨fun e ↦ (large e.ge).elim,fun e ↦ congrArg card e⟩⟩

end Cover

namespace Profile
variable (T : Profile k)

def OrientedBase : Prop := ∀ x, T.short (phase k x) → Oriented (k^2) T.τ k x (T.E x)

theorem active (hk : 100 ≤ k) (P : T.Transports) (h : T.OrientedBase) :
    (T.cover hk P).Active := by
  intro x hx
  obtain ⟨w,nn,present,le⟩ := h x hx
  refine ⟨w,nn,present,le.trans ?_⟩
  have sub := T.nested _ (show T.short (phase k x) from hx)
  change T.E x ≤ P.L.load x - T.ρ
  rw [P.longLoads x sub]
  have low : T.ρ + T.E x ≤ T.longMass x :=
    adjusted_le (T.long_enough hk _ sub) (T.sum _ sub) (T.bump x)
  linarith

theorem even_of_cuts (hk : 100 ≤ k) (even : Even k) (S : T.ShortCuts) (L : T.LongCuts)
    (base : T.OrientedBase)
    {B : Finset (Word (k^2))} (sep : KSeparated (B : Set (Word (k^2))) k) :
    B.card ≤ (lowerResidueFinset (k^2) 3 k).card ∧
      (B.card = (lowerResidueFinset (k^2) 3 k).card ↔ B = lowerResidueFinset (k^2) 3 k) := by
  obtain ⟨P⟩ := T.transports_of_cuts (by omega) S L
  exact (T.cover hk P).exact_even (T.active hk P base) (by omega) (by nlinarith)
    (even.pow_of_ne_zero (by omega)) sep

end Profile
end
end WeightedChains.DThree.SquareCover
