import WeightedChains.DThree.ThirdDiagonal.Shapes

/-! Match each exceptional extreme-pair slice to the full cube slice
with the same labelled zero and three. -/

namespace WeightedChains.DThree.ThirdDiagonal
open WeightedChains.Cube WeightedChains.DThree.Truncated WeightedChains.DThree.TwoDiagonals
open WeightedChains.DThree.Eventual Finset
noncomputable section

private theorem average_mon {m : ℕ} (B : Finset (Word (m+2))) (z : Word 2) (u : Word m) :
    ∑ p : Diagonal.Perm (m+2), score (fibre B p z) (mon u) =
      Orders m * score B (mon z*mon u) := by
  simp only [score_mon,Diagonal.orbitSum]
  rw [sum_comm]
  have each (q : Diagonal.Perm m) : (∑ p : Diagonal.Perm (m+2), Diagonal.marks (fibre B p z) q u) =
      score B (mon z*mon u) := by
    have eq : mon (Diagonal.rotate q u)=mon u := Equiv.prod_comp q (fun i ↦ X (u i))
    have h := score_mon B (Fin.append (Diagonal.rotate q u) z)
    rw [mon_append,eq,mul_comm] at h
    simpa [Diagonal.orbitSum,Diagonal.marks,fibre] using h.symm
  simp [each,Orders]

private theorem average_shape {m j s : ℕ} (dim : m=j+(2+s)) (B : Finset (Word (m+2))) (z : Word 2) :
    ∑ p : Diagonal.Perm (m+2), score (fibre B p z) (exceptional j s) =
      Orders m * score B (mon z*exceptional j s) := by
  subst m
  rw [← profile,mul_sum,map_sum,mul_sum]
  simp only [map_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun w _ ↦ average_mon B z (word w))

/-- A labelled Boolean excess of one forces a deficit in the full slice
with the same fixed extremes. -/
theorem paired_charge {k : ℕ} (hk : 2 ≤ k) (B : Finset (Word (2*k+3)))
    (sep : KSeparated (B : Set (Word (2*k+3))) k) :
    excess B k (pair*letters^(2*k+1))+excess B k (pair*exceptional 0 (2*k-1)) ≤ 0 := by
  let m := 2*k+1
  let s := 2*k-1
  let z := paired 1
  let A := lowerResidueFinset (m+2) 3 k
  let C := lowerResidueFinset m 3 k
  let Q := exceptional 0 s
  have dim : m=0+(2+s) := by dsimp [m,s]; omega
  have hz : rank z = 3 := by simp [z,paired_rank]
  have monz : mon z = pair := by simp [z,paired_mon]
  have localLe (p : Diagonal.Perm (m+2)) :
      (Orders m : ℤ)*((fibre B p z).card-(C.card : ℤ))+
      ((score (fibre B p z) Q : ℤ)-score (fibre A p z) Q) ≤ 0 := by
    let F := fibre B p z
    have sf : KSeparated (F : Set (Word m)) k := fibre_separated B sep p z
    have bound := cardinality (by omega : 0 < k) (by dsimp [m]; omega : m ≤ 2*k+2) F sf
    rw [fibre_lower _ _ hz]
    change (Orders m : ℤ)*(F.card-(C.card : ℤ))+((score F Q : ℤ)-score C Q) ≤ 0
    by_cases equal : F.card=C.card
    · have which := central_only (by dsimp [m]; omega : 2 ≤ m) hk (by dsimp [m]; omega) F sf equal
      have same : score F Q = score C Q := by
        rcases which with h | h
        · rw [h]
        · rw [h]
          change score (upperResidueFinset m 3 k) (exceptional 0 s)=
            score (lowerResidueFinset m 3 k) (exceptional 0 s)
          rw [dim]; exact shape_symmetric 0 s k
      rw [equal,same]; simp
    · have deficit : (F.card : ℤ)-C.card ≤ -1 := by change F.card ≤ C.card at bound; omega
      have upper := cost (n := m) (j := 0) (s := s) hk (by omega : 0 < k) dim
        (by dsimp [s]; omega) F sf
      change (score F Q : ℤ)-score C Q ≤ (Orders m : ℤ) at upper
      have mul := mul_le_mul_of_nonneg_left deficit (show (0:ℤ) ≤ Orders m by positivity)
      linarith
  have total := sum_le_sum (s := univ) (fun p _ ↦ localLe p)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at total
  have lhs := fibre_score (m := m) B z
  have rhs := fibre_score A z
  have cardA : (∑ p : Diagonal.Perm (m+2), C.card)=score A (mon z*letters^m) := by
    rw [rhs]
    exact sum_congr rfl (fun p _ ↦ by rw [fibre_lower p z hz])
  have left := average_shape (j := 0) (s := s) dim B z
  have right := average_shape (j := 0) (s := s) dim A z
  dsimp only [Q] at total
  simp only [← Nat.cast_sum,← lhs,cardA,left,right,monz,Nat.cast_mul,sum_const_zero] at total
  have pos : 0 < (Orders m : ℤ) := by exact_mod_cast Fintype.card_pos (α := Diagonal.Perm m)
  change (score B (pair*letters^m) : ℤ)-score A (pair*letters^m)+
      ((score B (pair*exceptional 0 s) : ℤ)-score A (pair*exceptional 0 s)) ≤ 0
  apply nonpos_of_mul_nonpos_right _ pos
  linarith only [total]

theorem middle_pair_rigid {k : ℕ} (hk : 2 ≤ k)
    (B : Finset (Word (2*k+3))) (sep : KSeparated (B : Set (Word (2*k+3))) k)
    (saturated : excess B k ((X 1*X 2)*letters^(2*k+1))=0) :
    ∃ r, (r=lowerMiddleRank (2*k+3) 3 ∨ r=upperMiddleRank (2*k+3) 3) ∧
      ∀ x, (∃ i, x i=1) → (∃ i, x i=2) → (x ∈ B ↔ rank x ≡ r [MOD 3*k+1]) := by
  let allowed (f : Face (2*k+3)) := f.a=1 ∧ f.b=2
  have orientation := common_orientation hk (by omega : 5 ≤ 2*k+3) B allowed (fun f ↦
    ⟨⟨f.i,f.j,f.ne,1,2,rfl⟩,⟨rfl,rfl⟩,rfl⟩) (by
      intro f
      apply face_choice_of B sep (central_only (by omega) hk (by omega)) f.val
      let z : Word 2 := ![f.val.a,f.val.b]
      have hr : rank z=3 := by simpa [rank,z,Fin.sum_univ_two] using f.val.sum
      have me : mon z=X 1*X 2 := by simp [mon,z,Fin.prod_univ_two,f.property.1,f.property.2]
      let A := lowerResidueFinset (2*k+3) 3 k
      have eq : score B (mon z*letters^(2*k+1))=score A (mon z*letters^(2*k+1)) := by
        rw [me]; change (score B _ : ℤ)-score A _=0 at saturated; omega
      rw [fibre_score,fibre_score] at eq
      have bound (p : Diagonal.Perm (2*k+3)) : (fibre B p z).card ≤ (fibre A p z).card := by
        rw [fibre_lower _ _ hr]; exact cardinality (by omega) (by omega) _ (fibre_separated B sep p z)
      intro p
      have q := (sum_eq_sum_iff_of_le (fun p _ ↦ bound p)).mp eq p (mem_univ _)
      rwa [fibre_lower _ _ hr] at q)
  obtain ⟨r,mid,rule⟩ := orientation
  refine ⟨r,mid,?_⟩
  rintro x ⟨i,hi⟩ ⟨j,hj⟩
  have ne : i ≠ j := fun e ↦ by rw [e,hj] at hi; contradiction
  exact rule ⟨i,j,ne,1,2,rfl⟩ ⟨rfl,rfl⟩ x ⟨hi,hj⟩

end
end WeightedChains.DThree.ThirdDiagonal
