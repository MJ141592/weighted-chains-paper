import Mathlib

/-! Widening the last digit interval and increasing the modulus translates every
omitted rank interval weakly away from the middle of the other coordinates. -/

namespace WeightedChains.PrimePadding

open Finset

/-- A rank profile with the middle at half of the integer span. -/
def CenteredUnimodal (w : ℤ → ℕ) (span : ℤ) : Prop :=
  (∀ i j, i ≤ j → 2*j ≤ span → w i ≤ w j) ∧
  (∀ i j, span ≤ 2*i → i ≤ j → w j ≤ w i)

/-- At most one last digit in [0,a] can give the central residue if a < p. -/
noncomputable def centralMass (w : ℤ → ℕ) (span p a : ℤ) : ℕ :=
  ∑ t ∈ Icc 0 span with ((span+a)/2-t)%p ≤ a, w t

private noncomputable def gaps (span p a : ℤ) : Finset ℤ :=
  (Icc 0 span).filter fun t ↦ a < ((span+a)/2-t)%p

private def inward (span p a t : ℤ) : ℤ :=
  let c := (span+a)/2
  let z := (span+(a+1))/2-t
  c - (z%(p+1)-1 + p*(z/(p+1)))

private theorem inward_spec {w : ℤ → ℕ} {S p a t : ℤ} (hS : 0 ≤ S)
    (ha : 0 ≤ a) (hp : a < p) (hw : CenteredUnimodal w S)
    (ht : t ∈ gaps S (p+1) (a+1)) :
    inward S p a t ∈ gaps S p a ∧ w t ≤ w (inward S p a t) ∧
    ((S+a)/2-inward S p a t)/p = ((S+(a+1))/2-t)/(p+1) ∧
    ((S+a)/2-inward S p a t)%p = ((S+(a+1))/2-t)%(p+1)-1 := by
  let c := (S+a)/2
  let c' := (S+(a+1))/2
  let j := (c'-t)/(p+1)
  let r := (c'-t)%(p+1)
  let u := inward S p a t
  have ht' := mem_filter.mp ht
  obtain ⟨t0,tS⟩ := mem_Icc.mp ht'.1
  have hlow : a+1 < r := ht'.2
  have hr : r < p+1 := Int.emod_lt_of_pos _ (by omega)
  have hr0 : 0 ≤ r-1 := by omega
  have hrp : r-1 < p := by omega
  have he : r+(p+1)*j=c'-t := Int.emod_add_mul_ediv _ _
  have hcu : c-u = r-1+p*j := by dsimp [u,inward,c,c',r,j]; ring
  have hdiv : (c-u)/p = j := by
    rw [hcu,Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt hr0 hrp,zero_add]
  have hmod : (c-u)%p = r-1 := by
    rw [hcu,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hr0 hrp]
  have hc : S+a-1 ≤ 2*c ∧ 2*c ≤ S+a := by dsimp [c]; omega
  have hcc : c ≤ c' ∧ c' ≤ c+1 := by dsimp [c,c']; omega
  have hshift : u-t = c-c'+j+1 := by linarith [hcu,he]
  have hpos : 0 < p := by omega
  have hu : (0 ≤ u ∧ u ≤ S) ∧ w t ≤ w u := by
    by_cases hj : 0 ≤ j
    · have hm := Int.mul_nonneg hpos.le hj
      have ut : t ≤ u := by omega
      have cen : 2*u ≤ S := by omega
      exact ⟨⟨by omega,by omega⟩,hw.1 _ _ ut cen⟩
    · have hm := Int.mul_nonneg hpos.le (show 0 ≤ -1-j by omega)
      have pu : p*j ≤ -p := by linarith
      have ut : u ≤ t := by omega
      have cen : S ≤ 2*u := by omega
      exact ⟨⟨by omega,by omega⟩,hw.2 _ _ cen ut⟩
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr hu.1,by change a < (c-u)%p; omega⟩,hu.2,hdiv,hmod⟩

/-- One-coordinate, one-modulus padding for arbitrary centered unimodal
profiles, including both parities of the middle and a gap of length zero. -/
theorem centralMass_le_pad {w : ℤ → ℕ} {S p a : ℤ} (hS : 0 ≤ S) (ha : 0 ≤ a)
    (hp : a < p) (hw : CenteredUnimodal w S) :
    centralMass w S p a ≤ centralMass w S (p+1) (a+1) := by
  let G := gaps S (p+1) (a+1)
  let f := inward S p a
  have inj : Set.InjOn f ↑G := by
    intro x hx y hy h
    have ax := inward_spec hS ha hp hw hx
    have ay := inward_spec hS ha hp hw hy
    change inward S p a x = inward S p a y at h
    have q := ax.2.2.1.symm.trans ((congrArg (fun u ↦ ((S+a)/2-u)/p) h).trans ay.2.2.1)
    have r := ax.2.2.2.symm.trans ((congrArg (fun u ↦ ((S+a)/2-u)%p) h).trans ay.2.2.2)
    have ex := Int.emod_add_mul_ediv ((S+(a+1))/2-x) (p+1)
    rw [q] at ex
    have ey := Int.emod_add_mul_ediv ((S+(a+1))/2-y) (p+1)
    omega
  have hgap : ∑ t ∈ G, w t ≤ ∑ t ∈ gaps S p a, w t := calc
    _ ≤ ∑ t ∈ G, w (f t) := sum_le_sum fun _ ht ↦ (inward_spec hS ha hp hw ht).2.1
    _ = ∑ t ∈ G.image f, w t := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset (by
      intro _ hy
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      exact (inward_spec hS ha hp hw ht).1)
  have partition (q b : ℤ) : centralMass w S q b + ∑ t ∈ gaps S q b, w t = ∑ t ∈ Icc 0 S, w t := by
    simpa only [centralMass,gaps,not_le] using
      (sum_filter_add_sum_filter_not (Icc 0 S) (fun t ↦ ((S+b)/2-t)%q ≤ b) w)
  have h := partition p a
  have h' := partition (p+1) (a+1)
  change ∑ t ∈ gaps S (p+1) (a+1), w t ≤ _ at hgap
  omega

end WeightedChains.PrimePadding
