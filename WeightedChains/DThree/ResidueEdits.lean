import WeightedChains.DThree.SectionPhases

/-! The cost of adding an arbitrary labelled word to an ordinary rank residue. -/
namespace WeightedChains.DThree.ResidueEdits

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section

variable {n k : ℕ}

/-- In any specified k-face through x one finds a comparable word of the
target phase. Its coordinates outside the face agree with x. -/
theorem face_neighbour (x : Word n) (r : Phase k) (S : Finset (Fin n)) (size : S.card = k) :
    ∃ y ∈ family n k r, (x ≤ y ∨ y ≤ x) ∧ differingCoordinates x y ⊆ S := by
  let lo : Word n := fun i ↦ if i ∈ S then 0 else x i
  let hi : Word n := fun i ↦ if i ∈ S then 3 else x i
  have lx : lo ≤ x := by
    intro i; by_cases h : i ∈ S <;> simp [lo,h]
  have xh : x ≤ hi := by
    intro i; by_cases h : i ∈ S
    · simp [hi,h,Fin.le_def]; have := (x i).isLt; omega
    · simp [hi,h]
  have span : rank hi = rank lo + 3*k := by
    have digits (i : Fin n) : (hi i).val = (lo i).val + if i ∈ S then 3 else 0 := by
      by_cases h : i ∈ S <;> simp [hi,lo,h]
    simp [rank,digits,sum_add_distrib,size,Nat.mul_comm]
  let g := (r-phase k lo).val
  have hg := ZMod.val_lt (r-phase k lo)
  have bound : rank lo + g ≤ rank hi := by dsimp [g]; omega
  have pick : ∃ y, lo ≤ y ∧ y ≤ hi ∧ (x ≤ y ∨ y ≤ x) ∧ rank y = rank lo + g := by
    by_cases low : rank lo + g ≤ rank x
    · obtain ⟨y,ly,yx,hy⟩ := DThree.exists_at_offset lx g low
      exact ⟨y,ly,yx.trans xh,Or.inr yx,hy⟩
    · obtain ⟨y,xy,yh,hy⟩ := DThree.exists_at_offset xh (rank lo + g - rank x) (by omega)
      exact ⟨y,lx.trans xy,yh,Or.inl xy,by omega⟩
  obtain ⟨y,ly,yh,comp,rank_eq⟩ := pick
  have phase_y : phase k y = r := by
    simp only [phase,rank_eq,Nat.cast_add,g,ZMod.natCast_zmod_val]; abel
  refine ⟨y,mem_family.mpr phase_y,comp,?_⟩
  intro i h
  by_contra out
  have lower : x i ≤ y i := by simpa [lo,out] using ly i
  have upper : y i ≤ x i := by simpa [hi,out] using yh i
  exact (mem_filter.mp h).2 (le_antisymm lower upper)

/-- Every coordinate set of size at least k contains the supports of at
least |T|−k+1 distinct missing words. -/
theorem local_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r)
    (T : Finset (Fin n)) (hk : k ≤ T.card) :
    T.card-k+1 ≤ ((family n k r \ B).filter (fun y ↦ differingCoordinates x y ⊆ T)).card := by
  classical
  let H := (family n k r \ B).filter (fun y ↦ differingCoordinates x y ⊆ T)
  have diff (y : Word n) (h : y ∈ H) : ∃ i, x i ≠ y i := by
    apply Function.ne_iff.mp
    intro e
    exact out (e ▸ (mem_sdiff.mp (mem_filter.mp h).1).1)
  let pick (y : {y // y ∈ H}) : Fin n := (diff y.val y.property).choose
  let V := H.attach.image pick
  have cardV : V.card ≤ H.card := card_image_le.trans_eq card_attach
  by_contra! small
  have free : k ≤ (T \ V).card := by
    have ineq := le_card_sdiff V T
    change H.card < _ at small
    omega
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq free
  obtain ⟨y,hy,comp,support⟩ := face_neighbour x r S size
  have ne : x ≠ y := fun eq ↦ out (eq ▸ hy)
  have short : hammingDistance x y ≤ k := (card_le_card support).trans_eq size
  have absent : y ∉ B := by
    intro h
    obtain le|le := comp
    · exact short.not_gt (sep inside h le ne)
    · exact short.not_gt ((hammingDistance_comm y x) ▸ sep h inside le ne.symm)
  let u : {y // y ∈ H} := ⟨y,mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hy,absent⟩,support.trans (sub.trans sdiff_subset)⟩⟩
  have use : pick u ∈ V := mem_image.mpr ⟨u,mem_attach _ _,rfl⟩
  have conflict : pick u ∈ differingCoordinates x y := mem_filter.mpr
    ⟨mem_univ _,(diff u.val u.property).choose_spec⟩
  exact (mem_sdiff.mp (sub (support conflict))).2 use

/-- Adding even one outsider forces at least n−k+1 holes in the target
residue. The bound holds for every phase and every labelled outsider. -/
theorem holes_of_outsider (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (hk : k ≤ n) (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r) :
    n-k+1 ≤ (family n k r \ B).card := by
  simpa using local_holes B sep r inside out univ (by simpa using hk)

/-- Double-counting the local holes gives a stronger bound when the missing
words lie at distance at least h from the inserted word. -/
theorem multiscale_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r)
    {h m : ℕ} (hm : h ≤ m) (km : k ≤ m)
    (far : ∀ y ∈ family n k r \ B, h ≤ hammingDistance x y) :
    n.choose m * (m-k+1) ≤ (family n k r \ B).card * (n-h).choose (m-h) := by
  classical
  let H := family n k r \ B
  let sets := (univ : Finset (Fin n)).powersetCard m
  let inc (T : Finset (Fin n)) (y : Word n) : ℕ := if differingCoordinates x y ⊆ T then 1 else 0
  have rows (T : Finset (Fin n)) (ht : T ∈ sets) : m-k+1 ≤ ∑ y ∈ H, inc T y := by
    obtain ⟨_,size⟩ := mem_powersetCard.mp ht
    rw [← size]
    simpa only [inc,← card_filter,H] using local_holes B sep r inside out T (size ▸ km)
  have cols (y : Word n) (hy : y ∈ H) : (∑ T ∈ sets, inc T y) ≤ (n-h).choose (m-h) := by
    obtain ⟨D,sub,size⟩ := exists_subset_card_eq (far y hy)
    have contain : sets.filter (differingCoordinates x y ⊆ ·) ⊆ sets.filter (D ⊆ ·) :=
      fun T ht ↦ mem_filter.mpr ⟨(mem_filter.mp ht).1,sub.trans (mem_filter.mp ht).2⟩
    have card := card_le_card contain
    rw [Finset.card_filter_powersetCard_subset D univ m (subset_univ _) (size ▸ hm)] at card
    simpa only [inc,← card_filter,card_univ,Fintype.card_fin,size] using card
  have left := sum_le_sum rows
  have right := sum_le_sum cols
  rw [sum_comm] at left
  exact (by simpa [sets,H] using left.trans right)

/-- Circular separation between a word's rank and the prescribed residue. -/
def phaseGap (x : Word n) (r : Phase k) : ℕ :=
  min (r-phase k x).val (phase k x-r).val

private theorem rank_lipschitz (x y : Word n) : rank x ≤ rank y + 3*hammingDistance x y := by
  have bound (i : Fin n) : (x i).val ≤ (y i).val + (if i ∈ differingCoordinates x y then 3 else 0) := by
    by_cases h : x i = y i
    · simp [h]
    · have mem : i ∈ differingCoordinates x y := mem_filter.mpr ⟨mem_univ _,h⟩
      simp [mem]; have := (x i).isLt; omega
  simpa [rank,sum_add_distrib,hammingDistance,Nat.mul_comm] using sum_le_sum (s := univ) (fun i _ ↦ bound i)

private theorem val_phase_sub {x y : Word n} (le : rank x ≤ rank y) :
    (phase k y-phase k x).val ≤ rank y - rank x := by
  rw [phase,phase,← Nat.cast_sub le,ZMod.val_natCast]
  exact Nat.mod_le _ _

theorem phaseGap_le (x y : Word n) : phaseGap x (phase k y) ≤ 3*hammingDistance x y := by
  rcases le_total (rank x) (rank y) with h|h
  · have inc := rank_lipschitz y x
    rw [hammingDistance_comm] at inc
    exact (min_le_left ..).trans ((val_phase_sub h).trans (by omega))
  · have inc := rank_lipschitz x y
    exact (min_le_right ..).trans ((val_phase_sub h).trans (by omega))

/-- Explicit binomial obstruction in terms of the inserted word's rank
alone. The intermediate dimension m can be chosen anywhere from k to n. -/
theorem phase_gap_cost (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r)
    {m : ℕ} (km : k ≤ m) (h : ℕ) (hm : h ≤ m) (gap : h ≤ (phaseGap x r + 2)/3) :
    n.choose m * (m-k+1) ≤ (family n k r \ B).card * (n-h).choose (m-h) := by
  apply multiscale_holes B sep r inside out hm km
  intro y hy
  have same := mem_family.mp (mem_sdiff.mp hy).1
  have dist := phaseGap_le (k := k) x y
  rw [same] at dist
  omega

/-- A nontrivial edit that adds at most n−k words strictly loses size. -/
theorem small_exchange (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (hk : k ≤ n) (r : Phase k) (changed : B ≠ family n k r)
    (few : (B \ family n k r).card ≤ n-k) : B.card < (family n k r).card := by
  by_cases sub : B ⊆ family n k r
  · exact card_lt_card (ssubset_of_subset_of_ne sub changed)
  · obtain ⟨x,hx,hr⟩ := not_subset.mp sub
    have gap := holes_of_outsider B sep hk r hx hr
    have h₁ := card_sdiff_add_card_inter B (family n k r)
    have h₂ := card_sdiff_add_card_inter (family n k r) B
    rw [inter_comm] at h₂
    omega

end
end WeightedChains.DThree.ResidueEdits
