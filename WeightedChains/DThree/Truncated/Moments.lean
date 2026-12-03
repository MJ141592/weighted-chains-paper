import WeightedChains.DThree.Truncated.Main
import WeightedChains.DThree.TailMatching

/-! Rank moments and uniqueness in a truncated four-letter cube. -/

namespace WeightedChains.DThree.Truncated.Moments
open WeightedChains.Cube WeightedChains.SupportBands WeightedChains.TailMatching Finset
noncomputable section

private abbrev Word (n : ℕ) := Cube n 3

private theorem split_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (B : Finset (Word (n+1)))
    (i : Fin (n+1)) (f : Word (n+1) → M) :
    ∑ x ∈ B, f x = ∑ a : Fin 4, ∑ y ∈ slice B i a, f (i.insertNth a y) := by
  classical
  let g (x : Word (n+1)) := if x ∈ B then f x else 0
  have eq := (Fin.insertNthEquiv (fun _ ↦ Fin 4) i).sum_comp g
  rw [Fintype.sum_prod_type] at eq
  simpa [g,TailMatching.slice,Finset.sum_filter,Fin.insertNthEquiv] using eq.symm

private theorem trunc_slice {n k R : ℕ} (i : Fin (n+1)) (a : Fin 4) (ha : a.val ≤ R) :
    slice (truncated (n+1) 3 k R) i a = truncated n 3 k (R-a.val) := by
  ext x
  simp only [TailMatching.mem_slice,truncated,mem_filter,mem_univ,true_and,inserted_rank]
  have e : R = a.val+(R-a.val) := by omega
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨by omega,?_⟩
    apply Nat.ModEq.add_left_cancel' a.val
    simpa only [← e] using h'
  · rintro ⟨h,h'⟩
    exact ⟨by omega, by simpa only [← e] using h'.add_left a.val⟩

private theorem slice_cap {n R : ℕ} (B : Finset (Word (n+1))) (cap : ∀ x ∈ B, rank x ≤ R)
    (i : Fin (n+1)) (a : Fin 4) : ∀ y ∈ slice B i a, rank y ≤ R-a.val := by
  intro y hy
  have h := cap _ (mem_slice.mp hy)
  rw [inserted_rank] at h
  omega

private theorem empty_slice {n R : ℕ} (B : Finset (Word (n+1))) (cap : ∀ x ∈ B, rank x ≤ R)
    (i : Fin (n+1)) (a : Fin 4) (ha : R < a.val) : slice B i a = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have h := cap _ (mem_slice.mp hy)
  rw [inserted_rank] at h
  omega

private theorem slice_sep {n k : ℕ} (B : Finset (Word (n+1))) (sep : KSeparated (B : Set (Word (n+1))) k)
    (i : Fin (n+1)) (a : Fin 4) : KSeparated (slice B i a : Set (Word n)) k := by
  intro x y hx hy le ne
  have diff : i.insertNth a x ≠ i.insertNth a y := fun e ↦ ne (by
    simpa using congrArg (fun w : Word (n+1) ↦ i.removeNth w) e)
  simpa only [inserted_dist] using sep (mem_slice.mp hx) (mem_slice.mp hy) (inserted_le i a le) diff

private theorem optimal_slices {n k R : ℕ} (hk : 0 < k) (h : 2*R ≤ 3*n) (cut : R ≤ n+k+1)
    (B : Finset (Word (n+1))) (sep : KSeparated (B : Set (Word (n+1))) k)
    (cap : ∀ x ∈ B, rank x ≤ R) (size : B.card = (truncated (n+1) 3 k R).card)
    (i : Fin (n+1)) (a : Fin 4) :
    (slice B i a).card = (slice (truncated (n+1) 3 k R) i a).card := by
  let A := truncated (n+1) 3 k R
  have acap : ∀ x ∈ A, rank x ≤ R := fun _ hx ↦ (mem_filter.mp hx).2.1
  have bound (d : Fin 4) : (slice B i d).card ≤ (slice A i d).card := by
    by_cases hd : d.val ≤ R
    · dsimp [A]
      rw [trunc_slice i d hd]
      exact cardinality hk (by omega) (by omega) _ (slice_sep B sep i d) (slice_cap B cap i d)
    · rw [empty_slice B cap i d (by omega),empty_slice A acap i d (by omega)]
  have b := split_sum B i (fun _ ↦ (1 : ℕ))
  have v := split_sum A i (fun _ ↦ (1 : ℕ))
  simp at b v
  apply (sum_eq_sum_iff_of_le (s := univ) (fun d _ ↦ bound d)).mp _ a (mem_univ _)
  simpa using b.symm.trans (size.trans v)

def factors (z : ℤ) : List ℤ → ℤ
  | [] => 1
  | a::l => (a-z) * factors z l

/-- The sums of all products of sufficiently few affine rank factors
agree between any extremiser and the displayed residue. -/
theorem rank_products (l : List ℤ) {n k R : ℕ} (hk : 0 < k) (len : l.length ≤ n)
    (mid : 2*R ≤ 3*(n-l.length)) (cut : R ≤ n-l.length+k+1)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (cap : ∀ x ∈ B, rank x ≤ R) (size : B.card = (truncated n 3 k R).card) (c : ℤ) :
    ∑ x ∈ B, factors (c+rank x) l = ∑ x ∈ truncated n 3 k R, factors (c+rank x) l := by
  classical
  induction l generalizing n R c with
  | nil => simpa [factors] using congrArg (fun m : ℕ ↦ (m:ℤ)) size
  | cons a l ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      simp only [List.length_cons] at len mid cut
      let A := truncated (n+1) 3 k R
      have acap : ∀ x ∈ A, rank x ≤ R := fun _ hx ↦ (mem_filter.mp hx).2.1
      have base := ih (by omega) (by omega) (by omega) B sep cap size c
      have coord (i : Fin (n+1)) :
          ∑ x ∈ B, (x i).val * factors (c+rank x) l =
            ∑ x ∈ A, (x i).val * factors (c+rank x) l := by
        rw [split_sum B i,split_sum A i]
        apply sum_congr rfl
        intro d _
        by_cases hd : d.val ≤ R
        · have v := optimal_slices hk (by omega) (by omega) B sep cap size i d
          rw [trunc_slice i d hd] at v
          dsimp only [A]
          rw [trunc_slice i d hd]
          simp only [Fin.insertNth_apply_same,inserted_rank,Nat.cast_add,← add_assoc,← mul_sum]
          rw [ih (by omega) (by omega) (by omega) _ (slice_sep B sep i d) (slice_cap B cap i d) v]
        · rw [empty_slice B cap i d (by omega),empty_slice A acap i d (by omega)]
      have expand (S : Finset (Word (n+1))) :
          ∑ x ∈ S, factors (c+rank x) (a::l) =
            (a-c)*(∑ x ∈ S, factors (c+rank x) l) -
            ∑ i, ∑ x ∈ S, (x i).val * factors (c+rank x) l := by
        rw [mul_sum,sum_comm,← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        simp only [factors,← sum_mul,rank,Nat.cast_sum]
        ring
      rw [expand,expand,base]
      exact congrArg (_ - ·) (sum_congr rfl (fun i _ ↦ coord i))

private theorem factors_append (z : ℤ) (a b : List ℤ) :
    factors z (a++b) = factors z a * factors z b := by
  induction a with
  | nil => simp [factors]
  | cons x xs ih => simp [factors,ih,mul_assoc]

private theorem factors_zero (z : ℤ) (a : List ℤ) : factors z a = 0 ↔ z ∈ a := by
  induction a with
  | nil => simp [factors]
  | cons x xs ih => simp [factors,ih,sub_eq_zero,eq_comm]

private def lowerRoots (R M : ℕ) : List ℤ :=
  (List.range (R/M)).map (fun i ↦ ((R-(i+1)*M : ℕ):ℤ))

private theorem root_iff {p R M : ℕ} (hp : p ≤ R) (hm : 0 < M) :
    p ≡ R [MOD M] ↔ p=R ∨ (p:ℤ) ∈ lowerRoots R M := by
  constructor
  · intro eqn
    obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' hp).mp eqn
    cases s with
    | zero => left; simp at hs; omega
    | succ s =>
      right
      have le : s+1 ≤ R/M := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
      apply List.mem_map.mpr
      refine ⟨s,List.mem_range.mpr (by omega),?_⟩
      have e : p = R-(s+1)*M := by rw [Nat.mul_comm (s+1) M]; omega
      exact_mod_cast e.symm
  · rintro (rfl | mem)
    · rfl
    · obtain ⟨s,hs,e⟩ := List.mem_map.mp mem
      have le : (s+1)*M ≤ R := (Nat.le_div_iff_mul_le hm).mp (List.mem_range.mp hs)
      have ep : R-(s+1)*M=p := by exact_mod_cast e
      apply (Nat.modEq_iff_dvd' hp).mpr
      refine ⟨s+1,?_⟩
      rw [Nat.mul_comm M (s+1)]
      omega

/-- The truncated residue is the unique maximizer when fixing twice the
number of its lower ranks plus one coordinates leaves the known size bound. -/
theorem unique {n k R : ℕ} (hk : 0 < k)
    (len : 2*(R/(3*k+1))+1 ≤ n)
    (mid : 2*R ≤ 3*(n-(2*(R/(3*k+1))+1)))
    (cut : R ≤ n-(2*(R/(3*k+1))+1)+k+1)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (cap : ∀ x ∈ B, rank x ≤ R) (size : B.card = (truncated n 3 k R).card) :
    B = truncated n 3 k R := by
  let M := 3*k+1
  let L := lowerRoots R M
  let test := (R:ℤ)::(L++L)
  have length : test.length = 2*(R/(3*k+1))+1 := by simp [test,L,lowerRoots,M]; omega
  have score (x : Word n) : factors (rank x) test =
      (R-(rank x:ℤ)) * (factors (rank x) L)^2 := by simp [test,factors,factors_append,pow_two]
  have vanishes (x : Word n) (le : rank x ≤ R) :
      factors (rank x) test = 0 ↔ x ∈ truncated n 3 k R := by
    rw [score]
    simp only [truncated,mem_filter,mem_univ,true_and,le,mul_eq_zero,sub_eq_zero,
      Int.natCast_inj,pow_two,or_self,factors_zero]
    simpa [L,M,Nat.mul_comm,eq_comm] using (root_iff (M := M) le (by dsimp [M]; omega)).symm
  have eq := rank_products test hk (length ▸ len) (length ▸ mid) (length ▸ cut) B sep cap size 0
  simp only [zero_add] at eq
  have zero : ∑ x ∈ B, factors (rank x) test = 0 := eq.trans (sum_eq_zero fun x hx ↦
    (vanishes x (mem_filter.mp hx).2.1).mpr hx)
  apply eq_of_subset_of_card_le _ size.ge
  intro x hx
  apply (vanishes x (cap x hx)).mp
  apply (sum_eq_zero_iff_of_nonneg ?_).mp zero x hx
  intro y hy
  rw [score]
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast cap y hy)) (sq_nonneg _)

end
end WeightedChains.DThree.Truncated.Moments
