import WeightedChains.DThree.ThreeLines

/-!
# From phase averages to labelled equality

If the average membership of a separated family over coordinate permutations
depends only on the rank residue, its cardinality is at most the largest
residue size. At equality every full test meets the labelled family.
-/
namespace WeightedChains.DThree.SquareCover
open WeightedChains.Cube Eventual Finset BandTransport
open Diagonal (Perm rotate marks orbitSum)
noncomputable section
variable {n k : ℕ}

theorem sum_avg (B : Finset (Word n)) : ∑ x, avg B x = B.card := by
  have hp : (Fintype.card (Perm n):ℝ) ≠ 0 := by positivity
  simp only [avg,←sum_div,←Nat.cast_sum,Diagonal.sum_orbit,Nat.cast_mul]
  rw [mul_div_cancel_left₀ _ hp]

theorem phase_rotate (k : ℕ) (p : Perm n) (x : Word n) :
    phase k (rotate p x) = phase k x := by
  have h : rank (rotate p x) = rank x := Equiv.sum_comp p (fun i ↦ (x i).val)
  rw [phase,phase,h]

theorem avg_zero_of_phase {B : Finset (Word n)} {x : Word n}
    (off : ∀ y ∈ B, phase k y ≠ phase k x) : avg B x = 0 := by
  have miss (p : Perm n) : rotate p x ∉ B := fun h ↦ off _ h (phase_rotate k p x)
  simp [avg,orbitSum,marks,miss]

/-- A saturated permutation average saturates the original test too. -/
theorem hit_of_avg {B T : Finset (Word n)}
    (sep : KSeparated (B : Set (Word n)) k) (test : Test k T)
    (full : 1 ≤ ∑ x ∈ T, avg B x) : (T.filter (· ∈ B)).card = 1 := by
  let hits (p : Perm n) := (T.filter fun x ↦ rotate p x ∈ B).card
  have small (p : Perm n) : hits p ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxt,hxb⟩ := mem_filter.mp hx
    obtain ⟨hyt,hyb⟩ := mem_filter.mp hy
    obtain ⟨le|ge,hd⟩ := test.2 x hxt y hyt
    · by_contra ne
      have h := sep hxb hyb (show rotate p x ≤ rotate p y from fun i ↦ le (p i))
        ((rotate p).injective.ne ne)
      rw [Diagonal.rotate_distance] at h
      omega
    · by_contra ne
      have h := sep hyb hxb (show rotate p y ≤ rotate p x from fun i ↦ ge (p i))
        ((rotate p).injective.ne (Ne.symm ne))
      rw [Diagonal.rotate_distance,hammingDistance_comm] at h
      omega
  have hp : (0:ℝ) < Fintype.card (Perm n) := by positivity
  simp only [avg,←sum_div,le_div_iff₀ hp,one_mul,←Nat.cast_sum,Nat.cast_le] at full
  unfold orbitSum at full
  rw [sum_comm] at full
  have paid : Fintype.card (Perm n) ≤ ∑ p, hits p := by
    simpa only [hits,card_filter,marks] using full
  have h : hits (Equiv.refl _) = 1 := by
    by_contra ne
    have strict := sum_lt_sum (s := univ) (fun p _ ↦ small p)
      ⟨Equiv.refl _,mem_univ _,lt_of_le_of_ne (small _) ne⟩
    exact (not_lt_of_ge paid) (by simpa using strict)
  exact h

theorem hits_of_phase_averages (hk : 2 ≤ k) (hn : 2 ≤ n)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (large : (lowerResidueFinset n 3 k).card ≤ B.card)
    (f : Phase k → ℝ) (constant : ∀ x, avg B x = f (phase k x)) : Hits k B := by
  intro T test
  apply hit_of_avg sep test
  let H := (lowerResidueFinset n 3 k).card
  have pos : 0 < H := by
    obtain ⟨x,hx,hp⟩ := test.phase_exists (lowerMiddleRank n 3)
    unfold H
    rw [←family_lower]
    exact card_pos.mpr ⟨x,mem_family.mpr hp⟩
  have nonneg (r : Phase k) : 0 ≤ f r := by
    obtain ⟨x,_,e⟩ := test.phase_exists r
    rw [←e,←constant]
    unfold avg
    positivity
  have one : ∑ x ∈ T, avg B x = ∑ r, f r := by
    simp only [constant]
    rw [←sum_fiberwise_of_maps_to' (t := univ) (g := phase k) (fun _ _ ↦ mem_univ _) f]
    simp only [sum_const,test.card_family,one_smul]
  have all : (B.card:ℝ) = ∑ r, (family n k r).card * f r := by
    rw [←sum_avg]
    simp only [constant]
    rw [←sum_fiberwise_of_maps_to' (t := univ) (g := phase k) (fun _ _ ↦ mem_univ _) f]
    simp only [family,sum_const,nsmul_eq_mul]
  rw [one]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < H by positivity)).mp
  rw [mul_one,mul_sum]
  apply le_trans (Nat.cast_le.mpr large : (H:ℝ) ≤ B.card)
  rw [all]
  exact sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (largest_residue hk hn r).1) (nonneg r)

end
end WeightedChains.DThree.SquareCover
