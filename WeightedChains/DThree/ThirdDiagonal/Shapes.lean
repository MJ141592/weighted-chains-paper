import WeightedChains.DThree.ThirdDiagonal.Spine

/-! Exact costs and reflection of the two exceptional mixed shapes. -/

namespace WeightedChains.DThree.ThirdDiagonal
open WeightedChains.Cube WeightedChains.DThree.Truncated WeightedChains.DThree.TwoDiagonals
open WeightedChains.DThree.Eventual Finset
noncomputable section

abbrev Orders (n : ℕ) := Fintype.card (Diagonal.Perm n)
abbrev Index (j s : ℕ) := Fin (3*j+1) × Fin 3 × Cube s 1

def word {j s : ℕ} (w : Index j s) : Word (j+(2+s)) :=
  Fin.append (seq j w.1.val) (Fin.append (binaryPath 2 w.2.1.val) (middleWord w.2.2))

theorem word_rank {j s : ℕ} (w : Index j s) :
    rank (word w) = w.1.val+(2+w.2.1.val)+(s+rank w.2.2) := by
  simp only [word,rank_join,seq_rank _ _ (Nat.le_of_lt_succ w.1.isLt),
    binary_rank (Nat.le_of_lt_succ w.2.1.isLt),middle_rank]; omega

theorem profile (j s : ℕ) : (∑ w : Index j s, mon (word w)) = exceptional j s := by
  simp only [Fintype.sum_prod_type,word,mon_append,← mul_sum,← sum_mul,middle_words]
  rw [Fin.sum_univ_eq_sum_range (fun h ↦ mon (binaryPath 2 h)),binary_profile,
    Fin.sum_univ_eq_sum_range (fun h ↦ mon (seq j h)),seq_profile,exceptional]
  ring

theorem rank_score {n : ℕ} (pred : ℕ → Prop) [DecidablePred pred] (x : Word n) :
    score (univ.filter fun y : Word n ↦ pred (rank y)) (mon x) = Orders n*(if pred (rank x) then 1 else 0) := by
  simp [score_mon,Diagonal.orbitSum,Diagonal.marks,rotate_rank,Orders]

private def flip (j s : ℕ) : Index j s ≃ Index j s :=
  Equiv.prodCongr Fin.revPerm (Equiv.prodCongr Fin.revPerm (reflectEquiv s 1))

theorem shape_symmetric (j s k : ℕ) :
    score (upperResidueFinset (j+(2+s)) 3 k) (exceptional j s) =
    score (lowerResidueFinset (j+(2+s)) 3 k) (exceptional j s) := by
  rw [← profile,map_sum,map_sum,← (flip j s).sum_comp (fun w ↦ score (upperResidueFinset _ 3 k) (mon (word w)))]
  apply sum_congr rfl
  intro w _
  have rankFlip : rank (word (flip j s w))=rank (reflect (word w)) := by
    rw [word_rank,rank_reflect,word_rank]
    change w.1.rev.val + (2+w.2.1.rev.val)+(s+rank (reflect w.2.2))=_
    rw [rank_reflect,Fin.val_rev,Fin.val_rev]
    have u := rank_le w.2.2
    have a := w.1.isLt
    have b := w.2.1.isLt
    omega
  have equiv := reflect_mem_upperResidueFinset_iff (k := k) (word w)
  simp only [upperResidueFinset,lowerResidueFinset,mem_filter,mem_univ,true_and] at equiv
  rw [upperResidueFinset,lowerResidueFinset,
    rank_score (fun r ↦ r ≡ upperMiddleRank (j+(2+s)) 3 [MOD 3*k+1]),
    rank_score (fun r ↦ r ≡ lowerMiddleRank (j+(2+s)) 3 [MOD 3*k+1])]
  simp only [rankFlip,equiv]

private theorem at_top {F T b c M : ℕ} (pos : 0 < M) (start : F≤b) (end' : b≤F+T)
    (span : T+1=2*M) (mid : c=F+(M-1)) (con : b ≡ c [MOD M]) :
    b=c ∨ b=F+T := by
  rcases le_total b c with h | h
  · left; by_contra ne
    have d := (Nat.modEq_iff_dvd' h).mp con
    have := Nat.le_of_dvd (by omega) d; omega
  · rcases eq_or_lt_of_le h with e | l
    · exact Or.inl e.symm
    · have d := (Nat.modEq_iff_dvd' h).mp con.symm
      have := Nat.le_of_dvd (by omega) d; omega

theorem cost {n k j s : ℕ} (hk : 2 ≤ k) (width : j < k) (dim : n=j+(2+s)) (span : 3*j+2+s+1=2*(k+2*j+1))
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    excess B k (exceptional j s) ≤ (Orders n : ℤ) := by
  subst n
  have localBound := mixed_from (s := s+2) (l := s) (u := 0) (e := 2) (t := 0) (j := j) B sep
    (by omega) width (by omega) (by omega)
  simp only [pow_zero,mul_one] at localBound
  rw [mul_comm (middle^s) (binaryPoly 2)] at localBound
  let A := lowerResidueFinset (j+(2+s)) 3 k
  let C := localResidue (j+(2+s)) k j
  let N := Orders (j+(2+s))
  change score B (exceptional j s) ≤ score C (exceptional j s) at localBound
  suffices bound : score C (exceptional j s) ≤ score A (exceptional j s)+N by
    change (score B (exceptional j s) : ℤ) - score A (exceptional j s) ≤ (N : ℤ)
    omega
  let top : Index j s := (Fin.last (3*j),Fin.last 2,fun _ ↦ 1)
  have single : ∑ w : Index j s, (if w=top then N else 0)=N := by simp
  rw [← profile,map_sum,map_sum,← single,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  dsimp only [A,C,lowerResidueFinset,localResidue]
  rw [rank_score (fun r ↦ r ≡ lowerMiddleRank (j+(2+s)) 3 [MOD k+2*j+1]),
      rank_score (fun r ↦ r ≡ lowerMiddleRank (j+(2+s)) 3 [MOD 3*k+1])]
  dsimp only [N]
  by_cases bad : ¬ rank (word w) ≡ lowerMiddleRank (j+(2+s)) 3 [MOD k+2*j+1]
  · simp [bad]
  have hc := not_not.mp bad
  rw [if_pos hc]
  by_cases ht : w=top
  · rw [if_pos ht]; simp
  by_cases ha : rank (word w) ≡ lowerMiddleRank (j+(2+s)) 3 [MOD 3*k+1]
  · simp [ha]
  exfalso
  have ur := rank_le w.2.2
  have ir := w.1.isLt
  have qr := w.2.1.isLt
  have rk := word_rank w
  have cen : lowerMiddleRank (j+(2+s)) 3 = (2+s)+(k+2*j+1-1) := by dsimp [lowerMiddleRank]; omega
  obtain e | e := at_top (F := 2+s) (T := 3*j+2+s) (by omega) (by omega) (by omega) span cen hc
  · exfalso; exact ha (e ▸ Nat.ModEq.refl _)
  · have all : rank w.2.2 = s := by omega
    have last : w.2.2=(fun _ ↦ (1 : Fin 2)) := by
      by_contra ne
      have h := rank_strictMono (y := fun _ : Fin s ↦ (1 : Fin 2))
        (show w.2.2 ≤ _ by intro i; change (w.2.2 i).val ≤ 1; have := (w.2.2 i).isLt; omega) ne
      simp [rank] at h
      change (∑ i, (w.2.2 i).val) = s at all
      omega
    have eq : w=top := Prod.ext (Fin.ext (by change w.1.val=3*j; omega))
      (Prod.ext (Fin.ext (by change w.2.1.val=2; omega)) last)
    contradiction

end
end WeightedChains.DThree.ThirdDiagonal
