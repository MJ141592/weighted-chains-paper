import WeightedChains.DThree.DeepFaces.Marked

/-! Uniform endpoint losses measured across all placements of a deep face. -/

namespace WeightedChains.DThree.DeepFaces
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Truncated
open WeightedChains.DThree.TwoDiagonals WeightedChains.DThree.PathPolynomial Finset
noncomputable section

private theorem single_layer {m k : ℕ} (small : m≤k) :
    lowerResidueFinset m 3 k = rankLayer m (lowerMiddleRank m 3) := by
  ext x
  have h := rank_le x
  simp only [lowerResidueFinset,rankLayer,mem_filter,mem_univ,true_and]
  change rank x % (3*k+1) = lowerMiddleRank m 3 % (3*k+1) ↔ _
  rw [Nat.mod_eq_of_lt (by omega : rank x < 3*k+1)]
  have l : lowerMiddleRank m 3 < 3*k+1 := by dsimp [lowerMiddleRank]; omega
  rw [Nat.mod_eq_of_lt l]

theorem planted_bound {m t k : ℕ} (hk : 0 < k) (F : Finset (Word (m+(t+t))))
    (sep : KSeparated (F : Set (Word (m+(t+t)))) k) (p : Diagonal.Perm (m+(t+t))) (small : m≤k) :
    (planted (rotateBack F p)).card ≤ (lowerResidueFinset m 3 k).card := by
  have a := planted_antichain _ (rotateBack_separated F p sep) small
  apply TwoDiagonals.cardinality hk (by omega)
  exact fun hx hy le ne ↦ (ne (a hx hy le)).elim

private theorem eleven_lower {k : ℕ} (hk : 11≤k) : (lowerResidueFinset 11 3 k).card = 440484 := by
  rw [single_layer hk]
  change (rankLayer 11 16).card = _
  rw [rankLayer,card_filter,HighDigits.bit_count 11 (fun s _ ↦ if s=16 then 1 else 0)]
  rfl

def onesBlock (m t : ℕ) : Finset (Fin (m+(t+t))) := univ.image (onesIndex m t)

private theorem onesCard (m t : ℕ) : (onesBlock m t).card = t := by
  have inj : Function.Injective (onesIndex m t) := by
    intro i j h
    apply Fin.ext
    have e := congrArg Fin.val h
    change m+i.val = m+j.val at e
    omega
  simp [onesBlock,card_image_of_injective _ inj]

abbrev permutationCount (n : ℕ) := Fintype.card (Diagonal.Perm n)

/-- A marked coordinate lands in a prescribed block on exactly its uniform
fraction of permutations. Cross multiplication also covers dimension zero. -/
theorem placement_count {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    n * (univ.filter (fun p : Diagonal.Perm n ↦ p i ∈ S)).card =
      permutationCount n * S.card := by
  let f (p : Diagonal.Perm n) (j : Fin n) : ℕ := if p j ∈ S then 1 else 0
  have same (j : Fin n) : (∑ p : Diagonal.Perm n, f p j) = ∑ p : Diagonal.Perm n, f p i := by
    let sw := Equiv.swap j i
    have h := Equiv.sum_comp (Equiv.mulRight sw) (fun p : Diagonal.Perm n ↦ f p j)
    simpa [f,sw,Equiv.Perm.mul_apply] using h.symm
  have column (p : Diagonal.Perm n) : (∑ j : Fin n, f p j) = S.card := by
    have h := Equiv.sum_comp p (fun j ↦ if j ∈ S then (1:ℕ) else 0)
    simpa [f] using h
  have h : (∑ j : Fin n, ∑ p : Diagonal.Perm n, f p j) =
      ∑ p : Diagonal.Perm n, ∑ j : Fin n, f p j := sum_comm
  simp only [same,column,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [card_filter]
  exact h

private theorem count_cost {m t k d : ℕ} (F : Finset (Word (m+(t+t)))) (i : Fin (m+(t+t)))
    (base : ∀ p, (planted (rotateBack F p)).card ≤ (lowerResidueFinset m 3 k).card)
    (marked : ∀ p, p i ∈ onesBlock m t → (planted (rotateBack F p)).card+d ≤ (lowerResidueFinset m 3 k).card) :
    (m+(t+t))*(∑ p : Diagonal.Perm (m+(t+t)), (planted (rotateBack F p)).card) +
       d*permutationCount (m+(t+t))*t ≤ (m+(t+t))*permutationCount (m+(t+t))*(lowerResidueFinset m 3 k).card := by
  let n := m+(t+t)
  let S := onesBlock m t
  have each (p : Diagonal.Perm n) : (planted (rotateBack F p)).card+(if p i∈S then d else 0) ≤
      (lowerResidueFinset m 3 k).card := by
    split_ifs with h
    · exact marked p h
    · simpa using base p
  have total := sum_le_sum (s := (univ : Finset (Diagonal.Perm n))) (fun p _ ↦ each p)
  simp only [sum_add_distrib,sum_ite,sum_const,nsmul_eq_mul,card_univ,Nat.cast_id,mul_zero,add_zero] at total
  have pos := placement_count i S
  rw [show S.card=t from onesCard m t] at pos
  have combined := Nat.mul_le_mul_left n total
  change n*(_+_ *d) ≤ n*(permutationCount n*_ ) at combined
  change n*(univ.filter (fun p : Diagonal.Perm n ↦ p i ∈ S)).card = permutationCount n*t at pos
  rw [Nat.mul_add,← Nat.mul_assoc] at combined
  rw [pos] at combined
  simpa only [n,mul_assoc,mul_left_comm,mul_comm] using combined

/-- The uniform planted-face score of a selected marked endpoint loses at
least fourteen times the fraction of the permutations covering the mark. -/
theorem even_average {t k : ℕ} (F : Finset (Word (10+(t+t))))
    (sep : KSeparated (F : Set (Word (10+(t+t)))) k) (large : 10≤k) (budget : 3+t≤k)
    {w : Word (10+(t+t))} (hw : w ∈ F) (i : Fin (10+(t+t))) (hi : 1 ≤ w i)
    (other : ∀ j, j ≠ i → w j=2) :
    (10+(t+t))*(∑ p : Diagonal.Perm (10+(t+t)), (planted (rotateBack F p)).card) +
       14*permutationCount (10+(t+t))*t ≤ (10+(t+t))*permutationCount (10+(t+t))*(lowerResidueFinset 10 3 k).card := by
  apply count_cost F i (fun p ↦ planted_bound (by omega) F sep p large)
  intro p h
  obtain ⟨a,_,ha⟩ := mem_image.mp h
  rw [single_layer large]
  change (planted (rotateBack F p)).card+14 ≤ (rankLayer 10 15).card
  rw [ten_central_card]
  exact marked_even F p sep large budget hw i hi other ha.symm

/-- The odd terminal face has a loss of four on the same fraction. -/
theorem odd_average {t k : ℕ} (F : Finset (Word (11+(t+t))))
    (sep : KSeparated (F : Set (Word (11+(t+t)))) k) (large : 11≤k) (budget : 4+t≤k)
    {w : Word (11+(t+t))} (hw : w ∈ F) (i : Fin (11+(t+t))) (hi : 1 ≤ w i)
    (other : ∀ j, j ≠ i → w j=2) :
    (11+(t+t))*(∑ p : Diagonal.Perm (11+(t+t)), (planted (rotateBack F p)).card) +
       4*permutationCount (11+(t+t))*t ≤ (11+(t+t))*permutationCount (11+(t+t))*(lowerResidueFinset 11 3 k).card := by
  apply count_cost F i (fun p ↦ planted_bound (by omega) F sep p large)
  intro p h
  obtain ⟨a,_,ha⟩ := mem_image.mp h
  rw [eleven_lower large]
  exact marked_odd F p sep large budget hw i hi other ha.symm

end
end WeightedChains.DThree.DeepFaces
