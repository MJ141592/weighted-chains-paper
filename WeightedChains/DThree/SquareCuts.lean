import WeightedChains.DThree.SquareEquality
import WeightedChains.DThree.CutVariation

/-!
# An exact square criterion using two systems of finite cuts

The inputs contain capacities, paths for the resets and prescribed type
masses. They need no real edge flows, separate subinterval transports
or choice of a competing separated family.
-/
namespace WeightedChains.DThree.SquareCover.Profile
open WeightedChains.Cube Eventual Finset BandTransport
noncomputable section
variable {k : ℕ} (T : Profile k)

/-- On the short band the fixed-price paths also cover the remote tails. -/
structure ShortCuts where
  D : ℕ
  pos : 0 < D
  short : D ≤ k
  A : Type
  R : Type
  finA : Fintype A
  finR : Fintype R
  eqA : DecidableEq A
  Z : Schedule (k^2) k D A R
  μ : ℕ → A → ℝ
  E : R → Finset ℕ
  fixed : ∀ t, (E t).Nonempty → Z.pivot t = none
  dis : ∀ t, Disjoint (range (D+1)) (E t)
  clique : ∀ t, RelativeOrbit.Clique k (range (D+1) ∪ E t) (Z.path t)
  cuts : Z.CutsFor μ
  cost : (∑ a, μ D a) = T.K
  loads : ∀ x, T.short (phase k x) → Z.load μ x + Z.credit E x = T.shortMass x
  tail : ∀ x, ¬T.long (phase k x) → ¬T.bulk x → 2 ≤ Z.load μ x + Z.credit E x

/-- Only the base cuts are needed for the cardinality estimate. -/
structure LongCuts where
  D : ℕ
  pos : 0 < D
  short : D ≤ k
  A : Type
  R : Type
  finA : Fintype A
  finR : Fintype R
  eqA : DecidableEq A
  Z : Schedule (k^2) k D A R
  μ : ℕ → A → ℝ
  cuts : Z.CutsFor μ
  cost : (∑ a, μ D a) = T.ρ * height k
  loads : ∀ x, T.long (phase k x) → Z.load μ x = T.longMass x

attribute [local instance] ShortCuts.finA ShortCuts.finR ShortCuts.eqA
  LongCuts.finA LongCuts.finR LongCuts.eqA

theorem transports_of_cuts (hk : 0 < k) (S : T.ShortCuts) (L : T.LongCuts) :
    Nonempty T.Transports := by
  obtain ⟨M,c,l⟩ := S.Z.measure_with_extras (by positivity) S.pos S.short S.μ
    (S.cuts.nonneg S.pos) S.cuts S.E S.fixed S.dis S.clique
  obtain ⟨N,d,r⟩ := L.Z.measure (by positivity) L.pos L.short L.μ (L.cuts.nonneg L.pos) L.cuts
  exact ⟨⟨M,N,c.trans S.cost,d.trans L.cost,
    fun x h ↦ (l x).trans (S.loads _ h),fun x h ↦ (congrFun r x).trans (L.loads _ h),
    fun x h t ↦ (S.tail _ h t).trans_eq (l x).symm⟩⟩

theorem bound_of_cuts (hk : 100 ≤ k) (S : T.ShortCuts) (L : T.LongCuts)
    {B : Finset (Word (k^2))} (sep : KSeparated (B : Set (Word (k^2))) k) :
    B.card ≤ (lowerResidueFinset (k^2) 3 k).card ∧
      (B.card = (lowerResidueFinset (k^2) 3 k).card → B.image (phase k) ⊆ core (k^2) k) := by
  obtain ⟨P⟩ := T.transports_of_cuts (by omega) S L
  let C := T.cover hk P
  refine ⟨?_,fun e ↦ C.support sep e.ge⟩
  have h := sum_le_sum (s := B) (fun x _ ↦ (C.total x).1)
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib] at h
  exact Nat.cast_le.mp ((h.trans
    (add_le_add (add_le_add (C.G.bound sep) (C.S.bound sep)) (C.L.bound sep))).trans C.cost)

/-- A linear equation on every tight cut, for each background direction. -/
def LineChanges (L : T.LongCuts) : Prop :=
  ∀ s x i, ∃ v : ℕ → L.A → ℝ, L.Z.Tangent L.μ v ∧
    ∀ z, T.long (phase k z) → L.Z.load v z = change T.long T.redistribution s x i z

theorem adjustable_of_cuts (hk : 0 < k) (L : T.LongCuts) (changes : T.LineChanges L) :
    Adjustable T.long T.redistribution T.longMass (T.ρ * height k) := by
  intro s x i ε ne
  obtain ⟨v,dir,hw⟩ := changes s x i
  obtain ⟨t,M,ht,cost,loads⟩ := dir.vary L.cuts (by positivity) L.pos L.short ε ne
  refine ⟨t,M,ht,(cost.trans L.cost).le,fun z h ↦ ?_⟩
  rw [loads,L.loads z h,hw z h]

/-- No subinterval classification or adjacent-pair transport is needed. -/
theorem exact_of_cuts (hk : 100 ≤ k) (S : T.ShortCuts) (L : T.LongCuts)
    (changes : T.LineChanges L)
    {B : Finset (Word (k^2))} (sep : KSeparated (B : Set (Word (k^2))) k) :
    B.card ≤ (lowerResidueFinset (k^2) 3 k).card ∧
    (B.card = (lowerResidueFinset (k^2) 3 k).card ↔
      B = lowerResidueFinset (k^2) 3 k ∨ B = upperResidueFinset (k^2) 3 k) :=
  T.exact_of_adjustable hk (T.transports_of_cuts (by omega) S L).some
    (T.adjustable_of_cuts (by omega) L changes) sep

end
end WeightedChains.DThree.SquareCover.Profile
