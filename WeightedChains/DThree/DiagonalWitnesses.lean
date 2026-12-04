import WeightedChains.DThree.DeepFaces.Planting

/-! Labelled lower-middle witnesses on a face containing all marked coordinates. -/

namespace WeightedChains.DThree.DiagonalWitnesses

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Truncated
open WeightedChains.DThree.TwoDiagonals WeightedChains.DThree.DeepFaces Finset

/-- The free coordinates consist of the marks and the ordinary positions, in that order.
The last two blocks will be frozen to ones and twos. -/
structure MarkedEndpoint (u f t : ℕ) where
  marked : Word u
  ordinary : Word f
  fixedOne : Word t
  fixedTwo : Word t
  ordinary_ge : (fun _ ↦ 2) ≤ ordinary
  fixedOne_ge : (fun _ ↦ 2) ≤ fixedOne
  fixedTwo_ge : (fun _ ↦ 2) ≤ fixedTwo

def MarkedEndpoint.word {u f t : ℕ} (x : MarkedEndpoint u f t) : Word ((u+f)+(t+t)) :=
  Fin.append (Fin.append x.marked x.ordinary) (Fin.append x.fixedOne x.fixedTwo)

private def ordinaryWord {f : ℕ} (S T : Finset (Fin f)) : Word f :=
  fun i ↦ if i ∈ S then 0 else if i ∈ T then 1 else 2

private def faceWord (u : ℕ) {f : ℕ} (S T : Finset (Fin f)) : Word (u+f) :=
  Fin.append (fun _ : Fin u ↦ 0) (ordinaryWord S T)

/-- The zero set on the ordinary positions recovers the chosen subset. -/
private def ordinaryZeros {u f : ℕ} (y : Word (u+f)) : Finset (Fin f) :=
  univ.filter fun i ↦ y (Fin.natAdd u i) = 0

private theorem recover {u f : ℕ} (S T : Finset (Fin f)) :
    ordinaryZeros (faceWord u S T) = S := by
  ext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;>
    simp [ordinaryZeros, faceWord, ordinaryWord, h, h']

private theorem rank_faceWord {u f : ℕ} {S T : Finset (Fin f)} (dis : Disjoint S T) :
    rank (faceWord u S T) + 2*S.card + T.card = 2*f := by
  have digit (i : Fin f) : ((ordinaryWord S T i).val + (if i ∈ S then 2 else 0))
        + (if i ∈ T then 1 else 0) = 2 := by
    by_cases hs : i ∈ S
    · have ht := (disjoint_left.mp dis) hs
      simp [ordinaryWord, hs, ht]
    · by_cases ht : i ∈ T <;> simp [ordinaryWord, hs, ht]
  have h := sum_congr (s₁ := (univ : Finset (Fin f))) rfl (fun i _ ↦ digit i)
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [faceWord, rank_join, show rank (fun _ : Fin u ↦ (0 : Digit)) = 0 by simp [rank], zero_add]
  simpa [rank, Nat.mul_comm] using h

private theorem typeOf_append {p q : ℕ} (x : Word p) (y : Word q) (d : Digit) :
    typeOf (Fin.append x y) d = typeOf x d + typeOf y d := by
  simp only [typeOf, card_filter]
  rw [Fin.sum_univ_add]
  simp

private theorem distance_ordinary {f : ℕ} (S T : Finset (Fin f)) (z : Word f)
    (high : (fun _ ↦ 2) ≤ z) :
    hammingDistance (ordinaryWord S T) z ≤ S.card + T.card + typeOf z 3 := by
  let D := univ.filter fun i ↦ z i = 3
  have sub : differingCoordinates (ordinaryWord S T) z ⊆ S ∪ T ∪ D := by
    intro i hi
    by_cases hs : i ∈ S
    · simp [hs]
    by_cases ht : i ∈ T
    · simp [ht]
    have ne : z i ≠ 2 := fun eq ↦ (mem_filter.mp hi).2 (by simp [ordinaryWord,hs,ht,eq])
    have two : 2 ≤ (z i).val := high i
    have top := (z i).isLt
    have diff : (z i).val ≠ 2 := fun h ↦ ne (Fin.ext h)
    have three : z i = 3 := Fin.ext (by change (z i).val = 3; omega)
    simp [D, three]
  have h := (card_le_card sub).trans (card_union_le _ _)
  have h' := card_union_le S T
  exact h.trans (Nat.add_le_add_right h' D.card)

private theorem absent {u f t k : ℕ} {F : Finset (Word ((u+f)+(t+t)))}
    (x : MarkedEndpoint u f t) (sep : KSeparated (F : Set (Word ((u+f)+(t+t)))) k)
    (selected : x.word ∈ F) (threes : typeOf x.word 3 ≤ u) (ht : 0 < t)
    (S T : Finset (Fin f)) (budget : t+2*u+S.card+T.card ≤ k) :
    faceWord u S T ∉ planted F := by
  intro hy
  have low : ordinaryWord S T ≤ x.ordinary := by
    intro i
    apply le_trans _ (x.ordinary_ge i)
    by_cases hs : i ∈ S <;> by_cases hT : i ∈ T <;>
      norm_num [ordinaryWord, hs, hT, Fin.le_def]
  have ord : Fin.append (faceWord u S T) (middlePair t) ≤ x.word :=
    join_le (join_le (fun _ ↦ Fin.zero_le _) low)
      (join_le (fun i ↦ (show (1 : Digit) ≤ 2 by norm_num [Fin.le_def]).trans (x.fixedOne_ge i))
        x.fixedTwo_ge)
  have ne : Fin.append (faceWord u S T) (middlePair t) ≠ x.word := by
    intro eq
    let i : Fin t := ⟨0, ht⟩
    have e := congrFun eq (Fin.natAdd (u+f) (Fin.castAdd t i))
    have one : 1 = x.fixedOne i := by simpa [MarkedEndpoint.word, middlePair] using e
    have two := x.fixedOne_ge i
    rw [← one] at two
    norm_num [Fin.le_def] at two
  have far := sep (mem_filter.mp hy).2 selected ord ne
  simp only [MarkedEndpoint.word, faceWord, middlePair, dist_join] at far
  simp only [MarkedEndpoint.word, typeOf_append] at threes
  have marks := dist_bound (fun _ : Fin u ↦ (0 : Digit)) x.marked
  have ones := dist_bound (fun _ : Fin t ↦ (1 : Digit)) x.fixedOne
  have ordinary := distance_ordinary S T x.ordinary x.ordinary_ge
  have twos := distance_ordinary ∅ ∅ x.fixedTwo x.fixedTwo_ge
  have empty : ordinaryWord (∅ : Finset (Fin t)) ∅ = (fun _ ↦ 2) := by
    funext i
    simp [ordinaryWord]
  rw [empty] at twos
  simp only [card_empty, zero_add] at twos
  omega

private theorem chooseOnes {f v : ℕ} (S : Finset (Fin f)) (room : S.card+v ≤ f) :
    ∃ T : Finset (Fin f), Disjoint S T ∧ T.card = v := by
  have left : v ≤ Sᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨T, sub, sz⟩ := exists_subset_card_eq left
  exact ⟨T, disjoint_left.mpr (fun _ hs ht ↦ (mem_compl.mp (sub ht)) hs), sz⟩

/-- On every compatible labelled face the lower middle layer omits at least one
vertex per choice of the ordinary zeros. Additional ones can be assigned anywhere
outside these zeros. In the diagonal application their number is zero or one. -/
theorem binomial_le_missing_vertices {u f t k a v : ℕ}
    {F : Finset (Word ((u+f)+(t+t)))} (x : MarkedEndpoint u f t)
    (sep : KSeparated (F : Set (Word ((u+f)+(t+t)))) k)
    (selected : x.word ∈ F) (threes : typeOf x.word 3 ≤ u)
    (ht : 0 < t) (room : a+v ≤ f)
    (middle : lowerMiddleRank (u+f) 3 + 2*a + v = 2*f) (budget : t+2*u+a+v ≤ k) :
    f.choose a ≤ (rankLayer (u+f) (lowerMiddleRank (u+f) 3) \ planted F).card := by
  classical
  calc
    f.choose a = ((univ : Finset (Fin f)).powersetCard a).card := by simp
    _ ≤ _ := by
      apply card_le_card_of_surjOn (ordinaryZeros (u := u))
      intro S hS
      have sz := (mem_powersetCard.mp hS).2
      obtain ⟨T, dis, ts⟩ := chooseOnes S (v := v) (by omega)
      refine ⟨faceWord u S T, mem_sdiff.mpr ⟨mem_rankLayer.mpr ?_, ?_⟩, recover S T⟩
      · have h := rank_faceWord (u := u) dis
        omega
      · exact absent x sep selected threes ht S T (by omega)

private theorem raise_zero {u f : ℕ} (S T : Finset (Fin f)) {i : Fin f} (hi : i ∈ S) :
    faceWord u S T ≤ faceWord u (S.erase i) (insert i T) := by
  apply join_le le_rfl
  intro j
  by_cases eq : j = i
  · subst j
    simp [ordinaryWord, hi]
  · simp [ordinaryWord, eq]

/-- If at least one ordinary zero is changed, each encoded lower vertex also has
a missing upper neighbour. Distinct ordinary zero sets give distinct middle edges. -/
theorem binomial_le_missed_edges {u f t k a v : ℕ}
    {F : Finset (Word ((u+f)+(t+t)))} (x : MarkedEndpoint u f t)
    (sep : KSeparated (F : Set (Word ((u+f)+(t+t)))) k)
    (selected : x.word ∈ F) (threes : typeOf x.word 3 ≤ u)
    (ht : 0 < t) (ha : 0 < a) (room : a+v ≤ f)
    (middle : lowerMiddleRank (u+f) 3 + 2*a + v = 2*f) (budget : t+2*u+a+v ≤ k) :
    f.choose a ≤ (Diagonal.missed (lowerMiddleRank (u+f) 3) (planted F)).card := by
  classical
  calc
    f.choose a = ((univ : Finset (Fin f)).powersetCard a).card := by simp
    _ ≤ _ := by
      apply card_le_card_of_surjOn (fun e : Word (u+f) × Word (u+f) ↦ ordinaryZeros e.1)
      intro S hS
      have sz := (mem_powersetCard.mp hS).2
      obtain ⟨T, dis, ts⟩ := chooseOnes S (v := v) (by omega)
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
      have ni := disjoint_left.mp dis hi
      have dis' : Disjoint (S.erase i) (insert i T) := by
        apply disjoint_left.mpr
        intro j hj hT
        obtain ⟨ne, hs⟩ := mem_erase.mp hj
        exact (mem_insert.mp hT).elim ne (disjoint_left.mp dis hs)
      have sz' := card_erase_of_mem hi
      have ts' := card_insert_of_notMem ni
      have lower := rank_faceWord (u := u) dis
      have upper := rank_faceWord (u := u) dis'
      refine ⟨(faceWord u S T, faceWord u (S.erase i) (insert i T)), Diagonal.mem_missed.mpr
        ⟨by omega, by omega, raise_zero S T hi, absent x sep selected threes ht S T (by omega),
        absent x sep selected threes ht _ _ (by omega)⟩, recover S T⟩

end WeightedChains.DThree.DiagonalWitnesses
