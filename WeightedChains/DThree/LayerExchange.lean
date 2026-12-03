import WeightedChains.DThree.GapCapacity
import WeightedChains.ReflectedFinsets

/-!
# Layer exchanges in the four-letter cube

For a nonempty set of insertions from rank `r + 1`, count forbidden neighbours
in the two original layers of ranks `r` and `r + 3*k + 1`. If the upper layer
is at or below the upper middle rank, there are strictly more neighbours than
insertions. The count applies to arbitrary labelled subsets of the new layer.
If the inner bounding layer is retained, downward compression handles
insertions from several ranks in the same gap. The same compression also
gives sharp bounds for separated families confined to a short outer tail.
-/

namespace WeightedChains.DThree

open WeightedChains.Cube Finset

private abbrev Digit := Fin 4

private def letters {n : ℕ} (s : Finset Digit) (x : Cube n 3) :=
  univ.filter fun i ↦ x i ∈ s

@[simp] private theorem mem_letters {n : ℕ} {s : Finset Digit} {x : Cube n 3} {i : Fin n} :
    i ∈ letters s x ↔ x i ∈ s := by simp [letters]

/-- Change selected digits by an involution. A move uses only coordinates
whose digits belong to its source alphabet. -/
private structure Flip where
  f : Digit → Digit
  source : Finset Digit
  target : Finset Digit
  inv : Function.Involutive f
  maps : ∀ j ∈ source, f j ∈ target
  disj : Disjoint source target

private def jump : Flip where
  f := ![3, 1, 2, 0]
  source := {0}
  target := {3}
  inv := by intro j; fin_cases j <;> rfl
  maps := by simp
  disj := by norm_num [Fin.ext_iff]

private def dropBit : Flip where
  f := ![1, 0, 3, 2]
  source := {1, 3}
  target := {0, 2}
  inv := by intro j; fin_cases j <;> rfl
  maps := by intro j hj; simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl <;> simp
  disj := by norm_num [Fin.ext_iff]

private def Flip.change {n : ℕ} (m : Flip) (x : Cube n 3) (I : Finset (Fin n)) :
    Cube n 3 := fun i ↦ if i ∈ I then m.f (x i) else x i

private def Flip.neighbours {n : ℕ} (m : Flip) (h : ℕ) (x : Cube n 3) :=
  ((letters m.source x).powersetCard h).image (m.change x)

private theorem Flip.changed_ne (m : Flip) {j : Digit} (hj : j ∈ m.source) : m.f j ≠ j :=
  fun heq ↦ disjoint_left.mp m.disj hj (heq ▸ m.maps j hj)

private theorem Flip.change_injOn {n : ℕ} (m : Flip) (x : Cube n 3) (h : ℕ) :
    Set.InjOn (m.change x) ((letters m.source x).powersetCard h : Set (Finset (Fin n))) := by
  intro I hI J hJ hEq
  have hI' := (mem_powersetCard.mp hI).1
  have hJ' := (mem_powersetCard.mp hJ).1
  ext i
  have heq := congrFun hEq i
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J
  · simp [hi, hj]
  · have h := m.changed_ne (mem_filter.mp (hI' hi)).2
    simp [Flip.change, hi, hj, h] at heq
  · have h := m.changed_ne (mem_filter.mp (hJ' hj)).2
    simp [Flip.change, hi, hj, Ne.symm h] at heq
  · simp [hi, hj]

private theorem Flip.card_neighbours {n : ℕ} (m : Flip) (h : ℕ) (x : Cube n 3) :
    (m.neighbours h x).card = (letters m.source x).card.choose h := by
  rw [Flip.neighbours, card_image_of_injOn (m.change_injOn x h), card_powersetCard]

private theorem Flip.target_count {n h : ℕ} (m : Flip) {x y : Cube n 3}
    (hy : y ∈ m.neighbours h x) :
    (letters m.target y).card = (letters m.target x).card + h := by
  obtain ⟨I, hI, rfl⟩ := mem_image.mp hy
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hI
  have hd : Disjoint (letters m.target x) I := by
    apply disjoint_left.mpr
    intro i hi hmem
    exact disjoint_left.mp m.disj (mem_filter.mp (hs hmem)).2 (mem_filter.mp hi).2
  have heq : letters m.target (m.change x I) = letters m.target x ∪ I := by
    ext i
    by_cases hi : i ∈ I
    · simp only [mem_letters, mem_union, hi, or_true, iff_true]
      simpa [Flip.change, hi] using m.maps _ (mem_letters.mp (hs hi))
    · simp only [mem_letters, mem_union, hi, or_false, Flip.change, if_false]
  rw [heq, card_union_of_disjoint hd, hc]

private theorem Flip.reverse_bound {n : ℕ} (m : Flip) (h : ℕ) (S : Finset (Cube n 3))
    (y : Cube n 3) :
    (S.filter (fun x ↦ y ∈ m.neighbours h x)).card ≤ (letters m.target y).card.choose h := by
  let back := ((letters m.target y).powersetCard h).image (m.change y)
  calc
    _ ≤ back.card := by
      apply card_le_card
      intro x hx
      obtain ⟨I, hI, hy⟩ := mem_image.mp (mem_filter.mp hx).2
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hI
      refine mem_image.mpr ⟨I, mem_powersetCard.mpr ⟨?_, hc⟩, ?_⟩
      · intro i hi
        simp [letters, ← hy, Flip.change, hi, m.maps _ (mem_filter.mp (hs hi)).2]
      · rw [← hy]
        funext i
        by_cases hi : i ∈ I <;> simp [Flip.change, hi, m.inv _]
    _ ≤ ((letters m.target y).powersetCard h).card := card_image_le
    _ = _ := card_powersetCard _ _

private theorem Flip.distance_le {n h : ℕ} (m : Flip) {x y : Cube n 3}
    (hy : y ∈ m.neighbours h x) : hammingDistance x y ≤ h := by
  obtain ⟨I, hI, rfl⟩ := mem_image.mp hy
  rw [← (mem_powersetCard.mp hI).2]
  apply card_le_card
  intro i hi
  by_contra hnot
  exact (mem_filter.mp hi).2 (by simp [Flip.change, hnot])

private theorem jump_rank {n k : ℕ} {x y : Cube n 3} (h : y ∈ jump.neighbours k x) :
    x ≤ y ∧ rank y = rank x + 3 * k := by
  obtain ⟨I, hI, rfl⟩ := mem_image.mp h
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hI
  have digit (i) (hi : i ∈ I) : x i = 0 := mem_singleton.mp (mem_filter.mp (hs hi)).2
  constructor
  · intro i
    by_cases hi : i ∈ I
    · rw [Flip.change, if_pos hi, digit i hi]
      exact Fin.zero_le _
    · simp [Flip.change, hi]
  · have eqn (i : Fin n) : (jump.change x I i).val = (x i).val + if i ∈ I then 3 else 0 := by
      by_cases hi : i ∈ I
      · rw [Flip.change, if_pos hi, if_pos hi, digit i hi]
        rfl
      · simp [Flip.change, hi]
    simp [rank, eqn, sum_add_distrib, hc, Nat.mul_comm]

private theorem drop_rank {n : ℕ} {x y : Cube n 3} (h : y ∈ dropBit.neighbours 1 x) :
    y ≤ x ∧ rank y + 1 = rank x := by
  obtain ⟨I, hI, rfl⟩ := mem_image.mp h
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hI
  have digit (i) (hi : i ∈ I) : x i = 1 ∨ x i = 3 := by
    simpa [dropBit] using (mem_filter.mp (hs hi)).2
  constructor
  · intro i
    by_cases hi : i ∈ I
    · rcases digit i hi with hd | hd <;> rw [Flip.change, if_pos hi, hd]
      · change (0 : ℕ) ≤ 1; omega
      · change (2 : ℕ) ≤ 3; omega
    · simp [Flip.change, hi]
  · have eqn (i : Fin n) : (x i).val = (dropBit.change x I i).val + if i ∈ I then 1 else 0 := by
      by_cases hi : i ∈ I
      · rcases digit i hi with hd | hd <;> rw [Flip.change, if_pos hi, if_pos hi, hd] <;> rfl
      · simp [Flip.change, hi]
    unfold rank
    conv_rhs => enter [2, i]; rw [eqn i]
    simp [sum_add_distrib, hc]

/-- This digit identity makes one of the two moves expand. The odd digits
are the sources of the downward move, and zero and three are the ends of
the upward move. -/
private theorem digit_balance {n : ℕ} (x : Cube n 3) :
    2 * rank x + (letters dropBit.source x).card + 4 * (letters jump.source x).card =
      3 * n + (letters dropBit.target x).card + 4 * (letters jump.target x).card := by
  have eqn (j : Digit) :
      2 * j.val + (if j ∈ dropBit.source then 1 else 0) + 4 * (if j ∈ jump.source then 1 else 0) =
        3 + (if j ∈ dropBit.target then 1 else 0) + 4 * (if j ∈ jump.target then 1 else 0) := by
    fin_cases j <;> norm_num [jump, dropBit, Fin.ext_iff]
  have h := Finset.sum_congr (s₁ := univ) rfl (fun (i : Fin n) _ ↦ eqn (x i))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] at h
  simpa only [rank, letters, Finset.card_filter, Nat.mul_comm n 3] using h

private def goesUp {n : ℕ} (k : ℕ) (x : Cube n 3) : Prop :=
  (letters jump.target x).card + k < (letters jump.source x).card

private noncomputable def moves {n : ℕ} (k : ℕ) (x : Cube n 3) : Finset (Cube n 3) := by
  classical
  exact if goesUp k x then jump.neighbours k x else dropBit.neighbours 1 x

private theorem choose_strict {a b k : ℕ} (hk : 0 < k) (hka : k ≤ a) (hab : a < b) :
    a.choose k < b.choose k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hpos : 0 < a.choose j := Nat.choose_pos (by omega)
  apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (show a + 1 ≤ b by omega))
  rw [Nat.choose_succ_succ]
  omega

private theorem room_to_drop {n k : ℕ} {x : Cube n 3} (hk : 1 < k)
    (hlow : 2 * (rank x + 3 * k) ≤ 3 * n + 1) (h : ¬ goesUp k x) :
    (letters dropBit.target x).card + 1 < (letters dropBit.source x).card := by
  have heq := digit_balance x
  unfold goesUp at h
  omega

/-- Giving each of a vertex's outgoing edges equal mass proves strict
expansion when its degree exceeds the incoming degree at every neighbour. -/
private theorem strict_expansion {α β : Type*} [DecidableEq β] (S : Finset α)
    (N : α → Finset β) (hs : S.Nonempty) (hn : ∀ x ∈ S, (N x).Nonempty)
    (hdeg : ∀ x ∈ S, ∀ y ∈ N x, (S.filter (fun a ↦ y ∈ N a)).card < (N x).card) :
    S.card < (S.biUnion N).card := by
  classical
  let T := S.biUnion N
  let R := fun x y ↦ y ∈ N x
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy⟩ := hn x hx
    exact ⟨y, mem_biUnion.mpr ⟨x, hx, hy⟩⟩
  have habove {x} (hx : x ∈ S) : T.bipartiteAbove R x = N x := by
    ext y
    exact ⟨fun h ↦ (mem_bipartiteAbove _).mp h |>.2,
      fun hy ↦ (mem_bipartiteAbove _).mpr ⟨mem_biUnion.mpr ⟨x, hx, hy⟩, hy⟩⟩
  suffices (S.card : ℚ) < T.card by exact_mod_cast this
  calc
    (S.card : ℚ) = ∑ x ∈ S, ∑ _y ∈ T.bipartiteAbove R x, ((N x).card : ℚ)⁻¹ := by
      trans ∑ _x ∈ S, (1 : ℚ)
      · simp
      apply sum_congr rfl
      intro x hx
      have hne : ((N x).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr (hn x hx)).ne'
      simp [habove hx, hne]
    _ = ∑ y ∈ T, ∑ x ∈ S.bipartiteBelow R y, ((N x).card : ℚ)⁻¹ :=
      sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow R _
    _ < ∑ _y ∈ T, (1 : ℚ) := by
      apply sum_lt_sum_of_nonempty hT
      intro y hy
      obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hy
      have hB : (S.bipartiteBelow R y).Nonempty := ⟨x, (mem_bipartiteBelow _).mpr ⟨hx, hxy⟩⟩
      have hpos : 0 < ((S.bipartiteBelow R y).card : ℚ) := by exact_mod_cast card_pos.mpr hB
      calc
        _ < ∑ _a ∈ S.bipartiteBelow R y, ((S.bipartiteBelow R y).card : ℚ)⁻¹ := by
          apply sum_lt_sum_of_nonempty hB
          intro a ha
          obtain ⟨hin, hed⟩ := (mem_bipartiteBelow _).mp ha
          apply (inv_lt_inv₀ (lt_trans hpos ?_) hpos).2
          all_goals exact_mod_cast hdeg a hin y hed
        _ = 1 := by simp [hpos.ne']
    _ = _ := by simp

private theorem moves_expand {n k s : ℕ} (hk : 1 < k)
    (hmid : 2 * (s + 3 * k) ≤ 3 * n + 1) (S : Finset (Cube n 3))
    (hs : S.Nonempty) (hr : ∀ x ∈ S, rank x = s) : S.card < (S.biUnion (moves k)).card := by
  classical
  apply strict_expansion S _ hs
  · intro x hx
    apply card_pos.mp
    by_cases hu : goesUp k x
    · rw [moves, if_pos hu, Flip.card_neighbours]
      unfold goesUp at hu
      exact Nat.choose_pos (by omega)
    · have hroom := room_to_drop hk (by rwa [hr x hx]) hu
      rw [moves, if_neg hu, Flip.card_neighbours, Nat.choose_one_right]
      omega
  · intro x hx y hy
    have shared {z : Cube n 3} (hz : z ∈ S) (hm : y ∈ moves k z) :
        goesUp k z ↔ goesUp k x := by
      by_cases a : goesUp k z <;> by_cases b : goesUp k x
      · exact iff_of_true a b
      · simp only [moves, a, if_true] at hm
        simp only [moves, b, if_false] at hy
        have := (jump_rank hm).2
        have := (drop_rank hy).2
        have := hr x hx
        have := hr z hz
        omega
      · simp only [moves, a, if_false] at hm
        simp only [moves, b, if_true] at hy
        have := (drop_rank hm).2
        have := (jump_rank hy).2
        have := hr x hx
        have := hr z hz
        omega
      · exact iff_of_false a b
    by_cases hu : goesUp k x
    · have hy' : y ∈ jump.neighbours k x := by simpa [moves, hu] using hy
      have sub : S.filter (fun z ↦ y ∈ moves k z) ⊆ S.filter (fun z ↦ y ∈ jump.neighbours k z) := by
        intro z hz
        obtain ⟨hz, hm⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz, by simpa [moves, (shared hz hm).2 hu] using hm⟩
      apply lt_of_le_of_lt ((card_le_card sub).trans (jump.reverse_bound k S y))
      rw [moves, if_pos hu, Flip.card_neighbours, jump.target_count hy']
      unfold goesUp at hu
      exact choose_strict (by omega) (by omega) hu
    · have hy' : y ∈ dropBit.neighbours 1 x := by simpa [moves, hu] using hy
      have sub : S.filter (fun z ↦ y ∈ moves k z) ⊆ S.filter (fun z ↦ y ∈ dropBit.neighbours 1 z) := by
        intro z hz
        obtain ⟨hz, hm⟩ := mem_filter.mp hz
        have hz' : ¬ goesUp k z := mt (shared hz hm).1 hu
        exact mem_filter.mpr ⟨hz, by simpa [moves, hz'] using hm⟩
      apply lt_of_le_of_lt ((card_le_card sub).trans (dropBit.reverse_bound 1 S y))
      simpa [moves, hu, Flip.card_neighbours, dropBit.target_count hy'] using
        room_to_drop hk (by rwa [hr x hx]) hu

/-- Suppose a family already contains ranks `s-1` and `s+3k`. Inserting
any nonempty subset of rank `s`, even with arbitrary deletions from the
original family, strictly decreases cardinality if the result is separated.
The upper bounding rank may be as high as the upper central rank. -/
theorem adjacent_exchange_strict_loss {n k s : ℕ} (hk : 1 < k)
    (hmid : 2 * (s + 3 * k) ≤ 3 * n + 1) (A B : Finset (Cube n 3))
    (hlayers : ∀ y, rank y + 1 = s ∨ rank y = s + 3 * k → y ∈ A)
    (hsep : KSeparated (B : Set (Cube n 3)) k) (hnew : (B \ A).Nonempty)
    (hr : ∀ x ∈ B \ A, rank x = s) : B.card < A.card := by
  classical
  let S := B \ A
  have sub : S.biUnion (moves k) ⊆ A \ B := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
    have hxb := (mem_sdiff.mp hx).1
    have hxr := hr x hx
    by_cases hu : goesUp k x
    · have hed : y ∈ jump.neighbours k x := by simpa [moves, hu] using hy
      obtain ⟨hle, hsum⟩ := jump_rank hed
      refine mem_sdiff.mpr ⟨hlayers y (Or.inr (by omega)), fun hyb ↦ ?_⟩
      have hne : x ≠ y := fun h ↦ by rw [h] at hsum; omega
      exact (jump.distance_le hed).not_gt (hsep hxb hyb hle hne)
    · have hed : y ∈ dropBit.neighbours 1 x := by simpa [moves, hu] using hy
      obtain ⟨hle, hsum⟩ := drop_rank hed
      refine mem_sdiff.mpr ⟨hlayers y (Or.inl (by omega)), fun hyb ↦ ?_⟩
      have hne : y ≠ x := fun h ↦ by rw [h] at hsum; omega
      have hdist := dropBit.distance_le hed
      rw [hammingDistance_comm] at hdist
      have := hsep hyb hxb hle hne
      omega
  have hlt := (moves_expand hk hmid S hnew hr).trans_le (card_le_card sub)
  change (B \ A).card < (A \ B).card at hlt
  have h1 := card_sdiff_add_card_inter B A
  have h2 := card_sdiff_add_card_inter A B
  rw [inter_comm] at h1
  omega

private def Antichain {n : ℕ} (S : Finset (Cube n 3)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≤ y → x = y

theorem distance_le_rank_sub {n d : ℕ} {x y : Cube n d} (hxy : x ≤ y) :
    hammingDistance x y ≤ rank y - rank x := by
  rw [hammingDistance, differingCoordinates, Finset.card_filter, rank, rank,
    ← Finset.sum_tsub_distrib _ (fun i _ ↦ (show (x i).val ≤ (y i).val from hxy i))]
  apply sum_le_sum
  intro i _
  by_cases hi : x i = y i
  · simp [hi]
  · have hn : (x i).val < (y i).val := lt_of_le_of_ne (hxy i) (fun e ↦ hi (Fin.ext e))
    simp [hi]
    omega

private theorem drop_preserves_cap {n : ℕ} {x y : Cube n 3}
    (hy : y ∈ dropBit.neighbours 1 x) :
    rank y + typeOf y 0 ≤ rank x + typeOf x 0 := by
  let Z := fun (z : Cube n 3) ↦ univ.filter (fun i ↦ z i = 0)
  have hsub : Z y ⊆ Z x ∪ differingCoordinates x y := by
    intro i hi
    by_cases he : x i = y i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he.trans (mem_filter.mp hi).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, he⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  change typeOf y 0 ≤ typeOf x 0 + hammingDistance x y at hc
  have hd := dropBit.distance_le hy
  have hr := (drop_rank hy).2
  omega

private theorem drop_shadow_expands {n : ℕ} (T : Finset (Cube n 3)) (ht : T.Nonempty)
    (room : ∀ x ∈ T, (letters dropBit.target x).card + 1 < (letters dropBit.source x).card) :
    T.card < (T.biUnion (dropBit.neighbours 1)).card := by
  apply strict_expansion T _ ht
  · intro x hx
    have h := room x hx
    apply card_pos.mp
    rw [Flip.card_neighbours, Nat.choose_one_right]
    omega
  · intro x hx y hy
    apply lt_of_le_of_lt (dropBit.reverse_bound 1 T y)
    simpa [Flip.card_neighbours, dropBit.target_count hy] using room x hx

private theorem compress_to_layer {n r : ℕ} (C : Cube n 3 → Prop)
    (room : ∀ x, r < rank x → C x →
      (letters dropBit.target x).card + 1 < (letters dropBit.source x).card)
    (closed : ∀ {x y}, y ∈ dropBit.neighbours 1 x → C x → C y)
    (h : ℕ) (S : Finset (Cube n 3))
    (ha : Antichain S) (hr : ∀ x ∈ S, r ≤ rank x ∧ rank x ≤ r + h)
    (hc : ∀ x ∈ S, r < rank x → C x) :
    let L := univ.filter (fun x : Cube n 3 ↦ rank x = r)
    S.card ≤ L.card ∧ ((∃ x ∈ S, r < rank x) → S.card < L.card) := by
  induction h generalizing S with
  | zero =>
    constructor
    · apply card_le_card
      intro x hx
      have hb := hr x hx
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    · rintro ⟨x, hx, hx'⟩
      have hb := hr x hx
      omega
  | succ h ih =>
    let T := S.filter (fun x ↦ rank x = r + h + 1)
    let P := S \ T
    let N := T.biUnion (dropBit.neighbours 1)
    have top {x} (hx : x ∈ T) : x ∈ S ∧ rank x = r + h + 1 := mem_filter.mp hx
    have rest {x} (hx : x ∈ P) : x ∈ S ∧ r ≤ rank x ∧ rank x ≤ r + h := by
      obtain ⟨hx, hnot⟩ := mem_sdiff.mp hx
      have hb := hr x hx
      have hne : rank x ≠ r + h + 1 := fun he ↦ hnot (mem_filter.mpr ⟨hx, he⟩)
      exact ⟨hx, hb.1, by omega⟩
    by_cases ht : T.Nonempty
    · have rankN {y} (hy : y ∈ N) : rank y = r + h := by
        obtain ⟨x, hx, hed⟩ := mem_biUnion.mp hy
        have he := (drop_rank hed).2
        have hb := (top hx).2
        omega
      have lower {x y} (hx : x ∈ P) (hy : y ∈ N) : ¬ x ≤ y := by
        obtain ⟨z, hz, hed⟩ := mem_biUnion.mp hy
        intro hxy
        have he := ha x (rest hx).1 z (top hz).1 (hxy.trans (drop_rank hed).1)
        exact (mem_sdiff.mp hx).2 (he ▸ hz)
      have disj : Disjoint P N := disjoint_left.mpr (fun _ hx hy ↦ lower hx hy le_rfl)
      have larger : S.card < (P ∪ N).card := by
        have hlt := drop_shadow_expands T ht (by
          intro x hx
          obtain ⟨hx, he⟩ := top hx
          exact room x (by omega) (hc x hx (by omega)))
        have heq := card_sdiff_add_card_eq_card (filter_subset (fun x ↦ rank x = r + h + 1) S)
        rw [card_union_of_disjoint disj]
        change P.card + T.card = S.card at heq
        change T.card < N.card at hlt
        omega
      have anti : Antichain (P ∪ N) := by
        intro x hx y hy hxy
        rcases mem_union.mp hx with hp | hn <;> rcases mem_union.mp hy with hq | hm
        · exact ha x (rest hp).1 y (rest hq).1 hxy
        · exact False.elim (lower hp hm hxy)
        · by_contra he
          have hs := rank_strictMono hxy he
          have hl := rankN hn
          have hu := (rest hq).2.2
          omega
        · by_contra he
          have hs := rank_strictMono hxy he
          rw [rankN hn, rankN hm] at hs
          omega
      have bounds (x) (hx : x ∈ P ∪ N) : r ≤ rank x ∧ rank x ≤ r + h := by
        rcases mem_union.mp hx with hp | hn
        · exact (rest hp).2
        · rw [rankN hn]; omega
      have cap (y) (hy : y ∈ P ∪ N) (hl : r < rank y) : C y := by
        rcases mem_union.mp hy with hp | hn
        · exact hc y (rest hp).1 hl
        · obtain ⟨x, hx, hed⟩ := mem_biUnion.mp hn
          obtain ⟨hs, he⟩ := top hx
          exact closed hed (hc x hs (by omega))
      have hlt := larger.trans_le (ih _ anti bounds cap).1
      exact ⟨hlt.le, fun _ ↦ hlt⟩
    · apply ih S ha _ hc
      intro x hx
      have hb := hr x hx
      have hne : rank x ≠ r + h + 1 := fun he ↦ ht ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
      exact ⟨hb.1, by omega⟩

/-- Retaining the full inner layer rules out beneficial exchanges from any
combination of ranks in the gap. Any nonempty insertion makes the portion
of the family in the half-open strip strictly smaller than the outer layer. -/
theorem gap_exchange_strict_loss {n k r : ℕ} (B : Finset (Cube n 3))
    (hk : k ≤ n) (hmid : 2 * (r + 3 * k + 1) ≤ 3 * n + 1)
    (hfull : ∀ y, rank y = r + 3 * k + 1 → y ∈ B)
    (hsep : KSeparated (B : Set (Cube n 3)) k)
    (hnew : ∃ x ∈ B, r < rank x ∧ rank x < r + 3 * k + 1) :
    (B.filter (fun x ↦ r ≤ rank x ∧ rank x < r + 3 * k + 1)).card <
      (univ.filter (fun x : Cube n 3 ↦ rank x = r)).card := by
  let S := B.filter (fun x ↦ r ≤ rank x ∧ rank x < r + 3 * k + 1)
  have cap (x) (hx : x ∈ S) (hl : r < rank x) : rank x + typeOf x 0 ≤ r + k :=
    rank_add_zeros_le_of_full_layer hk hmid hfull hsep (mem_filter.mp hx).1 hl
      (mem_filter.mp hx).2.2
  have bounds (x) (hx : x ∈ S) : r ≤ rank x ∧ rank x ≤ r + k := by
    have hl := (mem_filter.mp hx).2.1
    by_cases he : r = rank x
    · omega
    · have hc := cap x hx (by omega)
      omega
  have ha : Antichain S := by
    intro x hx y hy hxy
    by_contra hne
    have hd := hsep (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy hne
    have he := distance_le_rank_sub hxy
    have hl := (bounds x hx).1
    have hu := (bounds y hy).2
    omega
  obtain ⟨x, hx, hl, hu⟩ := hnew
  let C := fun x : Cube n 3 ↦ rank x + typeOf x 0 ≤ r + k
  have room (z) (hr : r < rank z) (hc : C z) :
      (letters dropBit.target z).card + 1 < (letters dropBit.source z).card := by
    have h := digit_balance z
    have hz : (letters jump.source z).card = typeOf z 0 := by simp [jump, letters, typeOf]
    unfold C at hc
    omega
  exact (compress_to_layer C room (fun hy h ↦ (drop_preserves_cap hy).trans h) k S ha bounds cap).2
    ⟨x, mem_filter.mpr ⟨hx, hl.le, hu⟩, hl⟩

/-- The finite rank layer of the four-letter cube. -/
def rankLayer (n s : ℕ) : Finset (Cube n 3) := univ.filter (fun x ↦ rank x = s)

@[simp] theorem mem_rankLayer {n s : ℕ} {x : Cube n 3} :
    x ∈ rankLayer n s ↔ rank x = s := by simp [rankLayer]

theorem reflect_rankLayer {n s : ℕ} (hs : s ≤ 3 * n) :
    reflectFinset (rankLayer n s) = rankLayer n (3 * n - s) := by
  ext x
  simp only [mem_reflectFinset_iff, mem_rankLayer, rank_reflect]
  have := rank_le x
  omega

/-- In an outer tail of rank-width at most `k` and strictly less than
half the dimension, the unique largest separated subset is its inner layer. -/
theorem upper_tail_bound {n k t : ℕ} (S : Finset (Cube n 3)) (hk : t ≤ k)
    (hn : 2 * t < n) (hs : ∀ x ∈ S, 3 * n - t ≤ rank x)
    (hsep : KSeparated (S : Set (Cube n 3)) k) :
    S.card ≤ (rankLayer n (3 * n - t)).card ∧
      (S.card = (rankLayer n (3 * n - t)).card → S = rankLayer n (3 * n - t)) := by
  have ha : Antichain S := by
    intro x hx y hy hxy
    by_contra he
    have hd := hsep hx hy hxy he
    have hb := distance_le_rank_sub hxy
    have hh := rank_le y
    have hl := hs x hx
    omega
  have room (x : Cube n 3) (hr : 3 * n - t < rank x) (_ : True) :
      (letters dropBit.target x).card + 1 < (letters dropBit.source x).card := by
    have part (j : Digit) :
        (if j ∈ dropBit.source then 1 else 0) + (if j ∈ dropBit.target then 1 else 0) = 1 := by
      fin_cases j <;> norm_num [dropBit, Fin.ext_iff]
    have deficit (j : Digit) : j.val + (if j ∈ dropBit.target then 1 else 0) ≤ 3 := by
      fin_cases j <;> norm_num [dropBit, Fin.ext_iff]
    have he := sum_congr (s₁ := univ) rfl (fun i _ ↦ part (x i))
    have hd := sum_le_sum (s := univ) (fun i _ ↦ deficit (x i))
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id, mul_one] at he hd
    simp only [rank, letters, card_filter] at hr ⊢
    omega
  have bounds (x) (hx : x ∈ S) : 3 * n - t ≤ rank x ∧ rank x ≤ 3 * n - t + t := by
    have := rank_le x
    exact ⟨hs x hx, by omega⟩
  have hh := compress_to_layer (fun _ ↦ True) room (fun _ _ ↦ trivial) t S ha bounds
    (fun _ _ _ ↦ trivial)
  refine ⟨hh.1, fun he ↦ eq_of_subset_of_card_le ?_ he.ge⟩
  intro x hx
  apply mem_rankLayer.mpr
  have hl := hs x hx
  by_contra hne
  exact (hh.2 ⟨x, hx, by omega⟩).ne he

theorem lower_tail_bound {n k t : ℕ} (S : Finset (Cube n 3)) (hk : t ≤ k)
    (hn : 2 * t < n) (hs : ∀ x ∈ S, rank x ≤ t)
    (hsep : KSeparated (S : Set (Cube n 3)) k) :
    S.card ≤ (rankLayer n t).card ∧
      (S.card = (rankLayer n t).card → S = rankLayer n t) := by
  have hh := upper_tail_bound (reflectFinset S) hk hn (by
    intro x hx
    have he := hs _ (mem_reflectFinset_iff.mp hx)
    rw [rank_reflect] at he
    omega) (kSeparated_reflectFinset hsep)
  rw [← reflect_rankLayer (by omega : t ≤ 3 * n), card_reflectFinset, card_reflectFinset] at hh
  exact ⟨hh.1, fun h ↦ by simpa using congrArg reflectFinset (hh.2 h)⟩

end WeightedChains.DThree

namespace WeightedChains.DThree

open WeightedChains.Cube Finset

private theorem drop_many_rank {n j : ℕ} {x y : Cube n 3} (h : y ∈ dropBit.neighbours j x) :
    y ≤ x ∧ rank y + j = rank x := by
  obtain ⟨I, hI, rfl⟩ := mem_image.mp h
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hI
  have digit (i) (hi : i ∈ I) : x i = 1 ∨ x i = 3 := by
    simpa [dropBit] using (mem_filter.mp (hs hi)).2
  constructor
  · intro i
    by_cases hi : i ∈ I
    · rcases digit i hi with hd | hd <;> rw [Flip.change, if_pos hi, hd]
      · change (0 : ℕ) ≤ 1; omega
      · change (2 : ℕ) ≤ 3; omega
    · simp [Flip.change, hi]
  · have eqn (i : Fin n) : (x i).val = (dropBit.change x I i).val + if i ∈ I then 1 else 0 := by
      by_cases hi : i ∈ I
      · rcases digit i hi with hd | hd <;> rw [Flip.change, if_pos hi, if_pos hi, hd] <;> rfl
      · simp [Flip.change, hi]
    unfold rank
    conv_rhs => enter [2, i]; rw [eqn i]
    simp [sum_add_distrib, hc]


private theorem Flip.expand_many {n q : ℕ} (m : Flip) (hq : 0 < q)
    (T : Finset (Cube n 3)) (ht : T.Nonempty)
    (room : ∀ x ∈ T, (letters m.target x).card + q < (letters m.source x).card) :
    T.card < (T.biUnion (m.neighbours q)).card := by
  apply strict_expansion T _ ht
  · intro x hx
    rw [← card_pos, Flip.card_neighbours]
    have := room x hx
    exact Nat.choose_pos (by omega)
  · intro x hx y hy
    apply lt_of_le_of_lt (m.reverse_bound q T y)
    rw [Flip.card_neighbours, m.target_count hy]
    exact choose_strict hq (by omega) (room x hx)

/-- A homogeneous set has more neighbours in two intermediate ranks than
it has words. The upper move raises full digits and the lower move drops
odd digits. The two incidence relations have different Hamming budgets. -/
theorem multi_flip_expansion {n p t j : ℕ} (S : Finset (Cube n 3))
    (hs : S.Nonempty) (ranks : ∀ x ∈ S, rank x = p) (ht : 0 < t) (hj : 0 < j)
    (balance : 2*p + 4*t + j < 3*n) :
    ∃ U D : Finset (Cube n 3), S.card < U.card + D.card ∧
      (∀ y ∈ U, ∃ x ∈ S, x ≤ y ∧ rank y = p+3*t ∧ hammingDistance x y ≤ t) ∧
      (∀ y ∈ D, ∃ x ∈ S, y ≤ x ∧ rank y+j = p ∧ hammingDistance y x ≤ j) := by
  classical
  let G := S.filter (goesUp t)
  let H := S \ G
  let U := G.biUnion (jump.neighbours t)
  let D := H.biUnion (dropBit.neighbours j)
  have gsub : G ⊆ S := filter_subset _ _
  have hsub : H ⊆ S := sdiff_subset
  have growG (nn : G.Nonempty) : G.card < U.card :=
    jump.expand_many ht G nn fun x hx ↦ (mem_filter.mp hx).2
  have growH (nn : H.Nonempty) : H.card < D.card := by
    apply dropBit.expand_many hj H nn
    intro x hx
    have h : ¬ goesUp t x := fun hu ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hsub hx,hu⟩)
    have heq := digit_balance x
    have hr := ranks x (hsub hx)
    unfold goesUp at h
    omega
  refine ⟨U,D,?_,?_,?_⟩
  · have eqn : H.card + G.card = S.card := card_sdiff_add_card_eq_card gsub
    have ns := card_pos.mpr hs
    by_cases hg : 0 < G.card <;> by_cases hh : 0 < H.card
    all_goals first | have g := growG (card_pos.mp hg) | skip
    all_goals first | have h := growH (card_pos.mp hh) | skip
    all_goals omega
  · intro y hy
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
    have hh := jump_rank h
    exact ⟨x,gsub hx,hh.1,(ranks x (gsub hx)) ▸ hh.2,jump.distance_le h⟩
  · intro y hy
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
    have hh := drop_many_rank h
    exact ⟨x,hsub hx,hh.1,hh.2.trans (ranks x (hsub hx)),hammingDistance_comm x y ▸ dropBit.distance_le h⟩

end WeightedChains.DThree
