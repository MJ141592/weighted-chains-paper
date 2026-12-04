import Mathlib

/-! The dehomogenized cyclic minors of the two-residue fibre incidence matrix. -/

namespace WeightedChains.DThree.FibreCompletion
open Polynomial Finset
open scoped Polynomial nonZeroDivisors

noncomputable section
variable {R : Type*} [CommRing R]

/-- The single-coordinate weight polynomial in the chart with zero-digit weight one. -/
def letters (a b c : R) : R[X] := 1 + C a * X + C b * X^2 + C c * X^3

private theorem letters_degree (a b c : R) : (letters a b c).natDegree ≤ 3 := by
  unfold letters
  compute_degree

private theorem letters_zero (a b c : R) : (letters a b c).coeff 0 = 1 := by
  simp [letters,coeff_X_pow]

private theorem letters_comp (a : R) :
    (letters (1:R) 1 1).comp (C a * X) = letters a (a^2) (a^3) := by
  simp only [letters,C_1,one_mul,add_comp,one_comp,X_comp,pow_comp,mul_pow,map_pow]

/-- Clearing the local rank denominators defines the normalized entries. -/
def Entries (k : ℕ) (a b c : R) (v : ℕ → R) : Prop :=
  ∀ s ≤ 3*k, ((letters a b c)^k).coeff s = ((letters (1:R) 1 1)^k).coeff s * v s

/-- Rank at most one for a sequence and its cyclic shift. -/
def CyclicMinors (k : ℕ) (v : ℕ → R) : Prop :=
  ∀ i ≤ 3*k, ∀ j ≤ 3*k, v i * v ((j+1)%(3*k+1)) = v j * v ((i+1)%(3*k+1))

private theorem const_pow (p : R[X]) (k : ℕ) : (p^k).coeff 0=(p.coeff 0)^k :=
  map_pow constantCoeff p k

variable [Algebra ℚ R]

private theorem unit_constant_pow_injective {p q : R[X]} {k : ℕ} (hk : 0 < k)
    (hp : p.coeff 0=1) (hq : q.coeff 0=1) (eq : p^k=q^k) : p=q := by
  let d := ∑ i ∈ range k, p^i*q^(k-1-i)
  have h : d*(p-q)=0 := by simpa [d,eq] using geom_sum₂_mul p q k
  have dc : d.coeff 0 = (k:R) := by
    simp [d,finsetSum_coeff,const_pow,hp,hq]
  have uni : IsUnit (k:R) := by
    have u : IsUnit (k:ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk.ne')
    simpa using u.map (algebraMap ℚ R)
  have reg := Polynomial.mem_nonzeroDivisors_of_coeff_mem 0 (dc ▸ uni.mem_nonZeroDivisors)
  exact sub_eq_zero.mp (reg.1 _ h)

omit [Algebra ℚ R] in
private theorem entries_shift {k : ℕ} (a : R) : Entries k a (a^2) (a^3) (fun i ↦ a^i) := by
  intro s _
  rw [← letters_comp,← pow_comp,comp_C_mul_X_coeff]

private theorem letters_from_entries {k : ℕ} (hk : 0 < k) {a b c y : R}
    (h : Entries k a b c (fun i ↦ y^i)) : a=y ∧ b=y^2 ∧ c=y^3 := by
  have poweq : (letters a b c)^k = (letters y (y^2) (y^3))^k := by
    ext s
    by_cases hs : s ≤ 3*k
    · rw [h s hs,entries_shift y s hs]
    · have bd (u v w : R) : ((letters u v w)^k).natDegree ≤ 3*k :=
        (natDegree_pow_le ..).trans (by nlinarith [letters_degree u v w])
      rw [coeff_eq_zero_of_natDegree_lt ((bd _ _ _).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((bd _ _ _).trans_lt (by omega))]
  have same := unit_constant_pow_injective hk (letters_zero ..) (letters_zero ..) poweq
  have coef (i : ℕ) := congrArg (fun p : R[X] ↦ p.coeff i) same
  have A := coef 1
  have B := coef 2
  have C0 := coef 3
  norm_num only [letters,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_one] at A B C0
  simpa using And.intro A (And.intro B C0)

/-- Over every rational algebra, the cyclic rank-one equations in the chart
$X_0=1$ cut out exactly $(1,a,a^2,a^3)$ with $a^{3k+1}=1$. -/
theorem exists_entries_cyclicMinors_iff {k : ℕ} (hk : 0 < k) (a b c : R) :
    (∃ v : ℕ → R, Entries k a b c v ∧ CyclicMinors k v) ↔
      b=a^2 ∧ c=a^3 ∧ a^(3*k+1)=1 := by
  constructor
  · rintro ⟨v,ent,minors⟩
    have zero := ent 0 (Nat.zero_le _)
    simp only [const_pow,letters_zero,one_pow,one_mul] at zero
    have step (i : ℕ) (hi : i ≤ 3*k) : v ((i+1)%(3*k+1))=v i*v 1 := by
      have e := minors 0 (Nat.zero_le _) i hi
      rw [← zero,one_mul] at e
      simpa only [Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1 < 3*k+1)] using e
    have pw (i : ℕ) (hi : i ≤ 3*k) : v i=(v 1)^i := by
      induction i with
      | zero => rw [← zero,pow_zero]
      | succ i ih =>
        have e := step i (by omega)
        rw [Nat.mod_eq_of_lt (by omega),ih (by omega),pow_succ] at *
        exact e
    have e := step (3*k) (le_refl _)
    rw [Nat.mod_self,← zero,pw (3*k) (le_refl _),← pow_succ] at e
    obtain ⟨ha,hb,hc⟩ := letters_from_entries (y := v 1) hk
      (a := a) (b := b) (c := c) (fun i hi ↦ (ent i hi).trans (by rw [pw i hi]))
    simpa only [ha] using And.intro hb (And.intro hc e.symm)
  · rintro ⟨rfl,rfl,ha⟩
    refine ⟨fun i ↦ a^i,entries_shift a,?_⟩
    have step (i : ℕ) (hi : i ≤ 3*k) : a^((i+1)%(3*k+1))=a^i*a := by
      rcases eq_or_lt_of_le hi with rfl|h
      · rw [Nat.mod_self,pow_zero,← pow_succ,ha]
      · rw [Nat.mod_eq_of_lt (by omega),pow_succ]
    intro i hi j hj
    dsimp only
    rw [step i hi,step j hj]
    ring

/-- Cardinality of local rank s on k active four-letter coordinates. -/
def width (k s : ℕ) : ℕ := ((1 + X + X^2 + X^3 : ℕ[X])^k).coeff s

theorem width_pos {k s : ℕ} (hs : s ≤ 3*k) : 0 < width k s := by
  induction k generalizing s with
  | zero =>
    obtain rfl : s=0 := by omega
    simp [width]
  | succ k ih =>
    let d := min s 3
    let j := s-d
    have short : d ≤ 3 := min_le_right ..
    have sum : j+d=s := Nat.sub_add_cancel (min_le_left ..)
    have pos := ih (s := j) (by dsimp [j,d]; omega)
    have one : (1+X+X^2+X^3 : ℕ[X]).coeff d=1 := by
      interval_cases d <;> norm_num [coeff_add,coeff_X_pow,coeff_one,coeff_X]
    change 0 < ((1+X+X^2+X^3 : ℕ[X])^(k+1)).coeff s
    rw [pow_succ,coeff_mul]
    refine lt_of_lt_of_le (b := ((1+X+X^2+X^3 : ℕ[X])^k).coeff j *
      (1+X+X^2+X^3 : ℕ[X]).coeff d) (by rwa [one,mul_one]) ?_
    exact Finset.single_le_sum (f := fun e : ℕ×ℕ ↦ ((1+X+X^2+X^3 : ℕ[X])^k).coeff e.1 *
      (1+X+X^2+X^3 : ℕ[X]).coeff e.2) (fun _ _ ↦ Nat.zero_le _) (by exact HasAntidiagonal.mem_antidiagonal.mpr (show (j,d).1+(j,d).2 = s from sum))

private theorem width_maps (k s : ℕ) : algebraMap ℚ R (width k s : ℚ)=
    ((letters (1:R) 1 1)^k).coeff s := by
  let Q := (1+X+X^2+X^3 : ℕ[X])
  have eq : (Q^k).map (Nat.castRingHom R)=(letters (1:R) 1 1)^k := by
    simp [Q,letters,Polynomial.map_pow]
  have e := congrArg (fun f : R[X] ↦ f.coeff s) eq
  change ((Q^k).map (Nat.castRingHom R)).coeff s = _ at e
  rw [coeff_map] at e
  exact (show algebraMap ℚ R (width k s : ℚ) = (Nat.castRingHom R) ((Q^k).coeff s) by
    simp [width,Q]).trans e

/-- The normalized coefficient used by the local rank-uniform path kernel. -/
def profile (k : ℕ) (a b c : R) (s : ℕ) : R :=
  algebraMap ℚ R (width k s : ℚ)⁻¹ * ((letters a b c)^k).coeff s

theorem profile_entries (k : ℕ) (a b c : R) : Entries k a b c (profile k a b c) := by
  intro s hs
  have nz : (width k s : ℚ) ≠ 0 := by exact_mod_cast (width_pos hs).ne'
  rw [← width_maps,profile,← mul_assoc,← map_mul,mul_inv_cancel₀ nz,map_one,one_mul]

/-- The matrix of actual normalized coefficients has rank at most one exactly
on the roots of unity embedded by the three successive powers. -/
theorem normalized_cyclicMinors_iff {k : ℕ} (hk : 0 < k) (a b c : R) :
    CyclicMinors k (profile k a b c) ↔ b=a^2 ∧ c=a^3 ∧ a^(3*k+1)=1 := by
  have known := exists_entries_cyclicMinors_iff hk a b c
  refine ⟨fun h ↦ known.mp ⟨_,profile_entries k a b c,h⟩,?_⟩
  intro h
  obtain ⟨v,ent,minor⟩ := known.mpr h
  have match' (j : ℕ) (hj : j ≤ 3*k) : profile k a b c j = v j := by
    have nz : (width k j : ℚ) ≠ 0 := by exact_mod_cast (width_pos hj).ne'
    have unit := (isUnit_iff_ne_zero.mpr nz).map (algebraMap ℚ R)
    rw [width_maps] at unit
    exact unit.mul_right_inj.mp (((profile_entries k a b c j hj).symm).trans (ent j hj))
  intro i hi j hj
  have modBound (s : ℕ) : s%(3*k+1)≤3*k := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  rw [match' i hi,match' j hj,match' _ (modBound _),match' _ (modBound _)]
  exact minor i hi j hj

end
end WeightedChains.DThree.FibreCompletion
