import WeightedChains.DThree.DeepFaces.Terminal

/-! The explicit set of 360 words used at both terminal dimensions. -/

namespace WeightedChains.DThree.DeepFaces
open WeightedChains.Cube WeightedChains.DThree.Diagonal Finset
noncomputable section

private def marked (i : Fin 10) (z : Finset (Fin 10)) : Word 10 :=
  fun l ↦ if l=i then 1 else if l∈z then 0 else 2

private def choices (i : Fin 10) := (univ.erase i).powersetCard 2

private theorem unmarked {i : Fin 10} {z} (hz : z ∈ choices i) : i ∉ z :=
  fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hz).1 h)).1 rfl

private theorem has_one {i l : Fin 10} {z} : marked i z l=1 ↔ l=i := by
  by_cases e : l=i <;> simp [marked,e]
  split <;> norm_num [Fin.ext_iff]

private theorem has_zero {i l : Fin 10} {z} (hz : z ∈ choices i) : marked i z l=0 ↔ l∈z := by
  by_cases e : l=i
  · subst l; simp [marked,unmarked hz]
  · simp only [marked,if_neg e]; split <;> simp_all

def witnesses : Finset (Word 10) := univ.biUnion fun i ↦ (choices i).image (marked i)

theorem witnesses_card : witnesses.card=360 := by
  have num (i : Fin 10) : ((choices i).image (marked i)).card=36 := by
    rw [card_image_of_injOn]
    · simp [choices, card_erase_of_mem, Nat.choose]
    · intro z hz v hv e
      ext l
      exact (has_zero hz).symm.trans ((congrArg (fun x : Word 10 ↦ x l=0) e).to_iff.trans (has_zero hv))
  rw [witnesses,card_biUnion]
  · simp [num]
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,e⟩ := mem_image.mp hy
    have eq := congrFun e i
    exact ne (has_one.mp (eq.trans (has_one.mpr rfl)))

/-- All the witnesses lie in the central layer of the ten-coordinate face,
within three downward coordinate changes from its all-two word. -/
theorem witness_spec {x} (hx : x ∈ witnesses) : rank x=15 ∧ x ≤ (fun _ ↦ 2) ∧
    hammingDistance x (fun _ ↦ 2) ≤ 3 := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  have cs := (mem_powersetCard.mp hz).2
  have exc := unmarked hz
  have digits (l : Fin 10) : ((marked i z l).val + (if l=i then 1 else 0)) +
      (if l∈z then 2 else 0) = 2 := by
    by_cases eq : l=i
    · subst l; simp [marked,exc]
    · by_cases h : l∈z <;> simp [marked,eq,h]
  have sum := Finset.sum_congr (s₁ := (univ : Finset (Fin 10))) rfl (fun l _ ↦ digits l)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_ite_mem,univ_inter,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  rw [cs] at sum
  norm_num at sum
  have r : rank (marked i z)=15 := by
    dsimp [rank]; omega
  refine ⟨r,?_,?_⟩
  · intro l
    by_cases same : l=i <;> by_cases zero : l∈z <;> norm_num [marked,same,zero,Fin.le_def]
  · change (univ.filter (fun l ↦ marked i z l ≠ 2)).card ≤ 3
    calc
      _ ≤ (insert i z).card := card_le_card (by
        intro l hl
        by_contra bad
        have h := mem_filter.mp hl
        simp only [mem_insert,not_or] at bad
        exact h.2 (by simp [marked,bad.1,bad.2]))
      _ = 3 := by rw [card_insert_of_notMem exc,cs]


/-- Excluding the three-change downward ball around all twos at the
central rank already forces the even terminal deficit. -/
theorem even_ball {F : Finset (Word 10)} (af : antichain F)
    (absent : ∀ y : Word 10, rank y=15 → y ≤ (fun _ ↦ 2) →
      hammingDistance y (fun _ ↦ 2) ≤ 3 → y ∉ F) : F.card+14 ≤ 116304 := by
  apply even_terminal af
  let P := F.filter (fun x ↦ rank x=15)
  have dis : Disjoint P witnesses := disjoint_left.mpr fun x hx hy ↦
    absent x (witness_spec hy).1 (witness_spec hy).2.1 (witness_spec hy).2.2 (mem_filter.mp hx).1
  have sub : P ∪ witnesses ⊆ rankLayer 10 15 := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,(witness_spec h).1⟩
  have bound := card_le_card sub
  rwa [card_union_of_disjoint dis,witnesses_card,ten_central_card] at bound

private theorem insert_ball (i : Fin 11) (d : Fin 4) (hd : d≤2) (y : Word 10)
    (hy : y ≤ (fun _ ↦ 2)) (dist : hammingDistance y (fun _ ↦ 2) ≤ 3) :
    i.insertNth (α := fun _ ↦ Fin 4) d y ≤ (fun _ ↦ 2) ∧
      hammingDistance (i.insertNth (α := fun _ ↦ Fin 4) d y) (fun _ ↦ 2) ≤ 4 := by
  refine ⟨fun l ↦ Fin.succAboveCases i (by simpa) (fun j ↦ by simpa using hy j) l,?_⟩
  simp only [hammingDistance,differingCoordinates,card_filter] at dist ⊢
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  split <;> omega

/-- The four-change downward ball around all twos in eleven coordinates
forces holes along an entire family of middle edges. -/
theorem odd_ball {F : Finset (Word 11)} (af : antichain F)
    (absent : ∀ y : Word 11, (rank y=16 ∨ rank y=17) → y ≤ (fun _ ↦ 2) →
      hammingDistance y (fun _ ↦ 2) ≤ 4 → y ∉ F) : F.card+4 ≤ 440484 := by
  let i : Fin 11 := 0
  apply odd_terminal af i
  rw [← witnesses_card]
  apply card_le_card
  intro x hx
  obtain ⟨rk,le,dist⟩ := witness_spec hx
  have a := insert_ball i 1 (by norm_num [Fin.le_def]) x le dist
  have b := insert_ball i 2 le_rfl x le dist
  refine mem_filter.mpr ⟨mem_univ _,by exact_mod_cast rk,absent _ (Or.inl ?_) a.1 a.2,
    absent _ (Or.inr ?_) b.1 b.2⟩
  all_goals rw [Eventual.rank_insert,rk]; rfl

end
end WeightedChains.DThree.DeepFaces
