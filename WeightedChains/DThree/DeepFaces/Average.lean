import WeightedChains.DThree.DeepFaces.Deficit

/-! Orbit scores of deeply planted faces without an ordering of the pair removals. -/

namespace WeightedChains.DThree.DeepFaces
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial
open WeightedChains.DThree.Truncated WeightedChains.DThree.TwoDiagonals WeightedChains.DThree.ThirdDiagonal
open Finset
noncomputable section

def facePoly (m t : ℕ) : Poly := (X 1*X 2)^t*letters^m

private theorem planted_profile (m t : ℕ) :
    ∑ y : Word m, mon (Fin.append y (middlePair t)) = facePoly m t := by
  simp only [mon_append,middlePair_mon,← sum_mul,all_words,facePoly]
  ring

private theorem average_mon {n : ℕ} (F : Finset (Word (n+2))) (z : Word 2) (u : Word n) :
    ∑ p : Diagonal.Perm (n+2), score (fibre F p z) (mon u) =
      Orders n * score F (mon z*mon u) := by
  simp only [score_mon,Diagonal.orbitSum]
  rw [sum_comm]
  have each (q : Diagonal.Perm n) : (∑ p : Diagonal.Perm (n+2), Diagonal.marks (fibre F p z) q u) =
      score F (mon z*mon u) := by
    have eq : mon (Diagonal.rotate q u)=mon u := Equiv.prod_comp q (fun i ↦ X (u i))
    have h := score_mon F (Fin.append (Diagonal.rotate q u) z)
    rw [mon_append,eq,mul_comm] at h
    simpa [Diagonal.orbitSum,Diagonal.marks,fibre] using h.symm
  simp [each,Orders]

private theorem lift_score {m t : ℕ} (F : Finset (Word ((m+(t+t))+2))) :
    ∑ p : Diagonal.Perm ((m+(t+t))+2), score (fibre F p (middlePair 1)) (facePoly m t) =
      Orders (m+(t+t))*score F (facePoly m (t+1)) := by
  have sp : facePoly m (t+1) = mon (middlePair 1) * facePoly m t := by
    simp only [facePoly,pow_succ,middlePair_mon]; ring
  rw [sp,← planted_profile,mul_sum,map_sum,mul_sum]
  simp only [map_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ average_mon F (middlePair 1) _

private theorem lift_excess {m t k : ℕ} (F : Finset (Word ((m+(t+t))+2))) :
    ∑ p : Diagonal.Perm ((m+(t+t))+2), excess (fibre F p (middlePair 1)) k (facePoly m t) =
      (Orders (m+(t+t)) : ℤ)*excess F k (facePoly m (t+1)) := by
  have eqA := lift_score (m := m) (t := t) (lowerResidueFinset ((m+(t+t))+2) 3 k)
  simp only [fibre_lower _ _ (by simp [middlePair_rank] : rank (middlePair 1)=3)] at eqA
  simp only [ThirdDiagonal.excess,sum_sub_distrib,← Nat.cast_sum,lift_score,eqA,Nat.cast_mul,mul_sub]

private theorem single {n k : ℕ} (hk : 2 ≤ k) (lim : n+3 ≤ 2*k+2)
    (F : Finset (Word (n+3))) (sep : KSeparated (F : Set (Word (n+3))) k) :
    excess F k (letters^(n+3)) ≤ excess F k (facePoly (n+1) 1) := by
  have h := seed_deficit hk lim F sep
  have hd := fibre_bound (m := n+1) (by omega : 0<k) (by omega) F sep (paired 1)
    (by simp [paired_rank])
  simp only [paired_mon,pow_one] at hd
  have outer : excess F k (pair*letters^(n+1)) ≤ 0 := sub_nonpos.mpr (Int.ofNat_le.mpr hd)
  dsimp only at h
  simp only [facePoly,pow_one]; omega

/-- Every pure middle-pair face extraction has coefficient one in the
central deficit bound. This compares the two polynomial scores directly. -/
theorem face_score {m k n : ℕ} (hm : 0 < m) (hk : 2 ≤ k) (t : ℕ)
    (dim : n=m+(t+t)) (lim : n ≤ 2*k+2) (F : Finset (Word n))
    (sep : KSeparated (F : Set (Word n)) k) :
    excess F k (letters^n) ≤ excess F k (facePoly m t) := by
  induction t generalizing n with
  | zero => subst n; simp [facePoly]
  | succ t ih =>
    let l := m+(t+t)
    have dim' : n=l+2 := by dsimp [l]; omega
    clear dim
    subst n
    have one_pair {a : ℕ} (pos : 0 < a) (lim' : a+2 ≤ 2*k+2) (G : Finset (Word (a+2)))
        (sep' : KSeparated (G : Set (Word (a+2))) k) :
        excess G k (letters^(a+2)) ≤ excess G k (facePoly a 1) := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
      exact single hk lim' G sep'
    apply (one_pair (a := l) (by dsimp [l]; omega) lim F sep).trans
    have part (p : Diagonal.Perm (l+2)) := ih rfl (by omega) (fibre F p (middlePair 1))
      (fibre_separated F sep p _)
    have total := sum_le_sum (s := (univ : Finset (Diagonal.Perm (l+2)))) (fun p _ ↦ part p)
    have liftL := lift_excess (m := l) (t := 0) (k := k) F
    simp only [Nat.zero_add,Nat.add_zero,facePoly,pow_zero,one_mul] at liftL
    change _ = (Orders l : ℤ)*excess F k (facePoly l 1) at liftL
    have liftR := lift_excess (m := m) (t := t) (k := k) F
    rw [liftL,liftR] at total
    exact le_of_mul_le_mul_left total (by exact_mod_cast Fintype.card_pos (α := Diagonal.Perm l))



/-- The bound on deeper faces only needs to hold after the first pair is fixed.
In particular, the ambient dimension may reach two more than that bound. -/
theorem first_face_score {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) (t : ℕ)
    (lim : m+(t+t) ≤ 2*k+2) (F : Finset (Word ((m+(t+t))+2)))
    (sep : KSeparated (F : Set (Word ((m+(t+t))+2))) k) :
    excess F k (facePoly (m+(t+t)) 1) ≤ excess F k (facePoly m (t+1)) := by
  let l := m+(t+t)
  have part (p : Diagonal.Perm (l+2)) := face_score hm hk t rfl lim (fibre F p (middlePair 1))
    (fibre_separated F sep p _)
  have total := sum_le_sum (s := (univ : Finset (Diagonal.Perm (l+2)))) (fun p _ ↦ part p)
  have liftL := lift_excess (m := l) (t := 0) (k := k) F
  simp only [Nat.zero_add,Nat.add_zero,facePoly,pow_zero,one_mul] at liftL
  change _ = (Orders l : ℤ)*excess F k (facePoly l 1) at liftL
  have liftR := lift_excess (m := m) (t := t) (k := k) F
  rw [liftL,liftR] at total
  exact le_of_mul_le_mul_left total (by exact_mod_cast Fintype.card_pos (α := Diagonal.Perm l))

end
end WeightedChains.DThree.DeepFaces
