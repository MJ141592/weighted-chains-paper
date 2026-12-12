import WeightedChains.DThree.LineCover
import WeightedChains.DThree.SquareMarginals

/-!
# From adjustable long transports to exact equality on squares

The short margin already forces a maximum family to miss the support
of the correction in each nonpeak phase. Only the long transport needs
to allow a change of one background at a time.
-/
namespace WeightedChains.DThree.SquareCover
open WeightedChains.Cube Eventual Finset BandTransport
noncomputable section
variable {n k : ℕ}

theorem Measure.load_le_cost (M : Measure n k) (x : Word n) : M.load x ≤ M.cost := by
  have sep : KSeparated (↑({x} : Finset (Word n)) : Set (Word n)) k := by
    intro a b ha hb _ ne
    exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  simpa using M.bound sep

namespace Profile
variable (T : Profile k)

/-- Redistribution in a given phase, with mass one on the long band. -/
def redistribution (r : Phase k) (z : Word (k^2)) : ℝ :=
  if phase k z = r then T.ψ z / mass r T.ψ else 0

theorem strict_ratio (hk : 100 ≤ k) (r : Phase k) (off : ¬Peak (k^2) r) :
    1 < T.C r := by
  apply lt_of_le_of_ne (T.margin hk r).1
  intro eq
  have same : width r = height k := by simpa only [←eq,one_mul] using T.ratio r
  have pos := T.full r
  unfold width height at *
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (family (k^2) k r).card by exact_mod_cast pos)
  have h := (largest_residue (n := k^2) (by omega) (by nlinarith) r).2 (by exact_mod_cast same)
  apply off
  have e := mem_family.mp hx
  rcases h with h|h
  · rw [h,←family_lower] at hx
    exact Or.inl (e.symm.trans (mem_family.mp hx))
  · rw [h,←family_upper] at hx
    exact Or.inr (e.symm.trans (mem_family.mp hx))

theorem tight (hk : 100 ≤ k) (P : T.Transports) (x : Word (k^2))
    (le : T.G.load x + P.S.load x + P.L.load x ≤ 1) :
    T.short (phase k x) ∧ (¬Peak (k^2) (phase k x) → T.ψ x = 0) := by
  let r := phase k x
  have gl := T.G.nonnegative x
  have sl := P.S.nonnegative x
  have ll := P.L.nonnegative x
  have inside (h : T.short r) : 1 ≤ T.C r ∧ T.shortRaw x ≤ P.S.load x ∧ T.ρ ≤ P.L.load x := by
    obtain ⟨c,a,w,nn,total,b⟩ := (T.cover hk P).inside x h
    exact ⟨c,a,(le_add_of_nonneg_right (extra_range T.pos.le _ _ nn total).1).trans b⟩
  have sub : T.short r := (combine (inner := T.short r) (intermediate := T.long r)
    (bulk := T.bulk x) ⟨gl,sl,ll⟩ (C := T.C r) (ρ := T.ρ) inside (T.dominates hk x)
    ((T.cover hk P).long x) (P.reserved x)).2 le
  refine ⟨sub,fun off ↦ ?_⟩
  obtain ⟨_,s,l⟩ := inside sub
  change 1-T.ρ-T.G.load x / T.C r ≤ P.S.load x at s
  have c := T.strict_ratio hk r off
  have zero : T.G.load x = 0 := by
    by_contra ne
    have h := div_lt_self (lt_of_le_of_ne gl (Ne.symm ne)) c
    linarith
  have kp : 0 < T.K := by
    have small := P.S.load_le_cost x
    have small' := P.L.load_le_cost x
    rw [P.shortCost] at small
    rw [P.longCost] at small'
    have paid : T.ρ*height k ≤ T.K := by unfold K; linarith [T.price]
    have all : 1 ≤ T.G.load x + P.S.load x + P.L.load x := ((T.cover hk P).total x).1
    linarith
  have diff : T.a r < T.C r-1 := by
    have gap := (T.margin hk r).2
    by_cases h : 0 < T.a r
    · exact (lt_mul_of_one_lt_left h c).trans_le gap
    linarith
  have room : mass r T.shortRaw < T.K := by
    apply sub_pos.mp
    apply (mul_pos_iff_of_pos_right (zero_lt_one.trans c)).mp
    exact (mul_pos kp (sub_pos.mpr diff)).trans_le (T.short_slack hk r sub)
  by_contra ne
  have gain := mul_pos (div_pos (sub_pos.mpr room) (T.sum r (T.nested r sub)))
    (lt_of_le_of_ne (T.bump x) (Ne.symm ne))
  have eq : P.S.load x =
      1-T.ρ-T.G.load x/T.C r + (T.K-mass r T.shortRaw)/mass r T.ψ * T.ψ x :=
    P.shortLoads x sub
  rw [zero,zero_div] at eq
  linarith only [eq,le,zero,l,gain]

/-- The same three measures suffice for the bound. To identify equality
it suffices to vary only the long measure on each background. -/
theorem exact_of_adjustable (hk : 100 ≤ k) (P : T.Transports)
    (flex : Adjustable T.long T.redistribution T.longMass (T.ρ * height k))
    {B : Finset (Word (k^2))} (sep : KSeparated (B : Set (Word (k^2))) k) :
    B.card ≤ (lowerResidueFinset (k^2) 3 k).card ∧
    (B.card = (lowerResidueFinset (k^2) 3 k).card ↔
      B = lowerResidueFinset (k^2) 3 k ∨ B = upperResidueFinset (k^2) 3 k) := by
  have hkn : k < k^2 := by nlinarith
  apply cardinality_and_uniqueness_of_residues (by omega) (by omega)
  intro largest
  have size := largest (lowerMiddleRank (k^2) 3)
  rw [family_lower] at size
  have pay : ∀ x ∈ B, 1 ≤ T.G.load x + P.S.load x + P.L.load x :=
    fun x _ ↦ ((T.cover hk P).total x).1
  have budget : T.G.cost + P.S.cost + P.L.cost ≤ height k := (T.cover hk P).cost
  have spend := (add_le_add (add_le_add (T.G.bound sep) (P.S.bound sep)) (P.L.bound sep)).trans budget
  have large : height k ≤ B.card := Nat.cast_le.mpr size
  have exactPay (x) (hx : x ∈ B) : T.G.load x + P.S.load x + P.L.load x ≤ 1 := by
    by_contra! h
    have fail := sum_lt_sum pay ⟨x,hx,h⟩
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at fail
    exact (fail.trans_le spend).not_ge large
  have sub (x) (hx : x ∈ B) := T.nested _ (T.tight hk P x (exactPay x hx)).1
  apply Hits.eq_global_family (by omega) hkn
  apply flex.hits (by omega) (by omega) sep size sub
  · rw [←sum_congr (s₁ := B) rfl (fun z hz ↦ P.longLoads z (sub z hz)),←P.longCost]
    have gain := sum_le_sum pay
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at gain
    linarith only [gain,T.G.bound sep,P.S.bound sep,budget,large]
  · intro r off z hz
    by_cases e : phase k z = r
    · subst r
      simp [redistribution,(T.tight hk P z (exactPay z hz)).2 off]
    simp [redistribution,e]

end Profile
end
end WeightedChains.DThree.SquareCover
