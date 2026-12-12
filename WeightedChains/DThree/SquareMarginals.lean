import WeightedChains.DThree.SixPhases
import WeightedChains.DThree.SquareFourier

/-!
# Exact residual marginals on the two bands

The input here consists of one measure of lists, estimates on the mass
lost in its rounding and deletions, and the background multipliers. All
masses use the cardinality convention (a word has mass one). The square
Fourier estimate suffices for the normalization, including at a tie for
the peak. The remaining transport problem is stated at the end.
-/
namespace WeightedChains.DThree.SquareCover
open WeightedChains.Cube Eventual Finset BandTransport
noncomputable section
variable {k n : ℕ}

theorem Measure.nonnegative (G : Measure n k) (x : Word n) : 0 ≤ G.load x := by
  apply sum_nonneg
  intro i _
  apply mul_nonneg (G.paid i)
  have h (y : Word n) : 0 ≤ avg {x} y := by unfold avg; positivity
  unfold RelativeOrbit.Row.charge
  exact add_nonneg (sum_nonneg fun _ _ ↦ h _) (div_nonneg
    (sum_nonneg fun _ _ ↦ h _) (add_nonneg zero_le_one (G.row i).nonneg))

def height (k : ℕ) : ℝ := (lowerResidueFinset (k^2) 3 k).card
def width (r : Phase k) : ℝ := (family (k^2) k r).card
def mass (r : Phase k) (f : Word (k^2) → ℝ) := ∑ x ∈ family (k^2) k r, f x

/-- Permitted relative loss as a function of the distance to the center.
The zero branch can also be used at either peak. -/
def Allowance (r : Phase k) (a : ℝ) : Prop :=
  a = 0 ∨ ∃ u : ℤ, (u : Phase k) = r ∧ 2 ≤ |2*u-3*(k:ℤ)^2| ∧
    |2*u-3*(k:ℤ)^2| ≤ 3*(k:ℤ)+1 ∧
    a = ((2*(u:ℝ)-3*(k:ℝ)^2)/(3*k+1))^2/128

theorem Allowance.bound (hk : 100 ≤ k) {r : Phase k} {a : ℝ} (h : Allowance r a) :
    0 ≤ a ∧ height k * a ≤ height k - width r := by
  rcases h with rfl|⟨u,rfl,near,fit,rfl⟩
  · have le : width r ≤ height k :=
      Nat.cast_le.mpr (largest_residue (n := k^2) (by omega) (by nlinarith) r).1
    exact ⟨le_rfl,by simpa using sub_nonneg.mpr le⟩
  · refine ⟨by positivity,?_⟩
    unfold height width
    linarith only [SquareFourier.phase_gap hk u near fit]

def adjust (K : ℝ) (f ψ : Word (k^2) → ℝ) (x : Word (k^2)) :=
  f x + (K-mass (phase k x) f)/mass (phase k x) ψ * ψ x

theorem adjusted_total (K : ℝ) (f ψ : Word (k^2) → ℝ) {r : Phase k}
    (hp : 0 < mass r ψ) : mass r (adjust K f ψ) = K := by
  have same : mass r (adjust K f ψ) = ∑ x ∈ family (k^2) k r,
      (f x + (K-mass r f)/mass r ψ * ψ x) :=
    sum_congr rfl fun _ h ↦ by rw [adjust,mem_family.mp h]
  rw [same,sum_add_distrib,←mul_sum]
  change mass r f + (K-mass r f)/mass r ψ * mass r ψ = K
  rw [div_mul_cancel₀ _ hp.ne']
  ring

theorem adjusted_le {K : ℝ} {f ψ : Word (k^2) → ℝ} {x : Word (k^2)}
    (enough : mass (phase k x) f ≤ K) (pos : 0 < mass (phase k x) ψ) (nn : 0 ≤ ψ x) :
    f x ≤ adjust K f ψ x :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr enough) pos.le) nn)

/-- The flexible constants let the two phase bands use the same theorem.
In the manuscript the tolerance at a phase is zero at the peaks and
the squared distance divided by 288 elsewhere. -/
structure Profile (k : ℕ) where
  G : Measure (k^2) k
  ρ : ℝ
  τ : ℝ
  rho : 0 ≤ ρ
  pos : 0 < τ
  short : Phase k → Prop
  long : Phase k → Prop
  nested : ∀ r, short r → long r
  bulk : Word (k^2) → Prop
  ψ : Word (k^2) → ℝ
  bump : ∀ x, 0 ≤ ψ x
  sum : ∀ r, long r → 0 < mass r ψ
  a : Phase k → ℝ
  allowed : ∀ r, Allowance r (a r)
  C : Phase k → ℝ
  ratio : ∀ r, C r * width r = height k
  full : ∀ r : Phase k, 0 < width r
  price : G.cost ≤ (1-2*ρ)*height k
  loss : ∀ r, short r → G.cost - mass r G.load ≤ ρ * height k * a r
  gap : ∀ r, ¬short r → 3*ρ < a r
  inner : ∀ x, bulk x → 1-3*ρ ≤ G.load x / C (phase k x)
  E : Word (k^2) → ℝ
  tiny : ∀ r, long r → mass r E ≤ ρ * height k * a r
  outer : ∀ x, ¬ short (phase k x) → long (phase k x) → ¬bulk x → 2 ≤ E x
  base : ∀ x, short (phase k x) → ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧
    ∑ i, w i = 1 ∧ extra (k^2) τ (phase k x) w ≤ E x

namespace Profile
variable (T : Profile k)

def K := (1-T.ρ)*height k - T.G.cost
def shortRaw (x : Word (k^2)) := 1-T.ρ-T.G.load x / T.C (phase k x)
def longRaw (x : Word (k^2)) := T.ρ + T.E x
def shortMass := adjust T.K T.shortRaw T.ψ
def longMass := adjust (T.ρ*height k) T.longRaw T.ψ

theorem short_total (r : Phase k) (hr : T.short r) : mass r T.shortMass = T.K :=
  adjusted_total _ _ _ (T.sum r (T.nested r hr))

theorem long_total (r : Phase k) (hr : T.long r) : mass r T.longMass = T.ρ * height k :=
  adjusted_total _ _ _ (T.sum r hr)

theorem margin (hk : 100 ≤ k) (r : Phase k) :
    1 ≤ T.C r ∧ T.C r * T.a r ≤ T.C r - 1 := by
  obtain ⟨nn,available⟩ := (T.allowed r).bound hk
  rw [←T.ratio r] at available
  have hh : 0 ≤ T.C r * width r := by rw [T.ratio]; unfold height; positivity
  have wp := T.full r
  constructor <;> apply (mul_le_mul_iff_left₀ wp).mp <;>
    linarith only [available,mul_nonneg hh nn]

theorem short_slack (hk : 100 ≤ k) (r : Phase k) (hr : T.short r) :
    T.K * (T.C r-1-T.a r) ≤ (T.K-mass r T.shortRaw) * T.C r := by
  have id : mass r T.shortRaw = (1-T.ρ)*width r - mass r T.G.load / T.C r := by
    have same : mass r T.shortRaw = ∑ x ∈ family (k^2) k r, (1-T.ρ-T.G.load x/T.C r) :=
      sum_congr rfl fun _ h ↦ by rw [shortRaw,mem_family.mp h]
    rw [same,sum_sub_distrib,←sum_div,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have pos : 0 < T.C r := lt_of_lt_of_le zero_lt_one (T.margin hk r).1
  have paid : T.ρ*height k ≤ T.K := by unfold K; linarith [T.price]
  have room := (T.loss r hr).trans (mul_le_mul_of_nonneg_right paid ((T.allowed r).bound hk).1)
  rw [id,sub_mul,sub_mul,div_mul_cancel₀ _ pos.ne',mul_assoc (1-T.ρ),
    mul_comm (width r),T.ratio]
  unfold K at *
  linarith only [room]

theorem short_enough (hk : 100 ≤ k) (r : Phase k) (hr : T.short r) :
    mass r T.shortRaw ≤ T.K := by
  obtain ⟨le,gap⟩ := T.margin hk r
  have lower : 0 ≤ T.K := by
    have np : 0 ≤ T.ρ*height k := mul_nonneg T.rho (by unfold height; positivity)
    unfold K
    linarith [T.price]
  have comp := (le_mul_of_one_le_left ((T.allowed r).bound hk).1 le).trans gap
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_right (zero_lt_one.trans_le le)).mp
  exact (mul_nonneg lower (sub_nonneg.mpr comp)).trans (T.short_slack hk r hr)

theorem long_enough (hk : 100 ≤ k) (r : Phase k) (hr : T.long r) :
    mass r T.longRaw ≤ T.ρ*height k := by
  have h := mul_le_mul_of_nonneg_left ((T.allowed r).bound hk).2 T.rho
  have t := T.tiny r hr
  simp only [mass,longRaw,sum_add_distrib,sum_const,nsmul_eq_mul] at *
  unfold width at h
  linarith only [h,t]

theorem dominates (hk : 100 ≤ k) (x : Word (k^2))
    (far : ¬ T.short (phase k x)) (bulk : T.bulk x) : 1 < T.G.load x := by
  let r := phase k x
  obtain ⟨le,h⟩ := T.margin hk r
  have pos : 0 < T.C r := by linarith
  have gain := mul_lt_mul_of_pos_left (T.gap r far) pos
  have inner := (le_div_iff₀ pos).mp (T.inner x bulk)
  linarith only [gain,h,inner]

/-- Exact clique transport of the two adjusted marginals. Outside the
long band the short transport also reserves the indicated tail sites. -/
structure Transports where
  S : Measure (k^2) k
  L : Measure (k^2) k
  shortCost : S.cost = T.K
  longCost : L.cost = T.ρ * height k
  shortLoads : ∀ x, T.short (phase k x) → S.load x = T.shortMass x
  longLoads : ∀ x, T.long (phase k x) → L.load x = T.longMass x
  reserved : ∀ x, ¬T.long (phase k x) → ¬T.bulk x → 2 ≤ S.load x

def cover (hk : 100 ≤ k) (P : T.Transports) : Cover (k^2) k where
  G := T.G
  S := P.S
  L := P.L
  ρ := T.ρ
  τ := T.τ
  pos := T.pos
  C x := T.C (phase k x)
  inner x := T.short (phase k x)
  mid x := T.long (phase k x)
  bulk := T.bulk
  cost := by
    rw [P.shortCost,P.longCost]
    change _ ≤ height k
    unfold K
    exact le_of_eq (by ring)
  nonneg x := ⟨T.G.nonnegative x,P.S.nonnegative x,P.L.nonnegative x⟩
  inside x h := by
    have l := T.nested _ h
    obtain ⟨w,nn,tot,base⟩ := T.base x h
    rw [P.shortLoads x h,P.longLoads x l]
    refine ⟨(T.margin hk _).1,adjusted_le (T.short_enough hk _ h) (T.sum _ l) (T.bump x),
      w,nn,tot,?_⟩
    exact (add_le_add_right base _).trans (adjusted_le (T.long_enough hk _ l) (T.sum _ l) (T.bump x))
  gaussian := T.dominates hk
  long x far l tail := by
    rw [P.longLoads x l]
    apply le_trans _ (adjusted_le (T.long_enough hk _ l) (T.sum _ l) (T.bump x))
    unfold longRaw
    linarith [T.rho,T.outer x far l tail]
  reserved := P.reserved

end Profile

theorem bounded_of_profiles (input : ∃ N : ℕ, ∀ k ≥ N, ∃ T : Profile k, Nonempty T.Transports) :
    ∃ C : ℕ, ∀ k : ℕ, ∀ B : Finset (Word (k^2)), Largest k B →
      (B.image (phase k)).card ≤ C := by
  obtain ⟨N,hN⟩ := input
  apply bounded_of_eventual_covers
  refine ⟨max N 100,fun k hk ↦ ?_⟩
  obtain ⟨T,⟨P⟩⟩ := hN k (by omega)
  exact ⟨T.cover (by omega) P⟩

end
end WeightedChains.DThree.SquareCover
