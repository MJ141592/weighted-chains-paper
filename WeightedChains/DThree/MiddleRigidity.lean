import WeightedChains.DThree.LayerExchange

/-!
# Rigidity given a full central layer

For `2k < n` and `ceil(3n/2) ≤ 4k+1`, a largest separated family among
those containing a specified full middle layer is uniquely determined.
-/

namespace WeightedChains.DThree

open WeightedChains.Cube Finset

private theorem three_layer_rigidity {n k c a b : ℕ} (B : Finset (Cube n 3))
    (hn : 2 * k < n) (ha : a ≤ k) (hb : b ≤ k)
    (hca : c = a + 3 * k + 1) (hcb : 3 * n - c = b + 3 * k + 1)
    (hmid₁ : 2 * c ≤ 3 * n + 1) (hmid₂ : 3 * n ≤ 2 * c + 1)
    (hfull : ∀ x, rank x = c → x ∈ B) (hsep : KSeparated (B : Set (Cube n 3)) k) :
    let A := univ.filter (fun x : Cube n 3 ↦ rank x ≡ c [MOD 3 * k + 1])
    B.card ≤ A.card ∧ (B.card = A.card → B = A) := by
  let A := univ.filter (fun x : Cube n 3 ↦ rank x ≡ c [MOD 3 * k + 1])
  let D := B.filter (fun x ↦ rank x < c)
  let U := B.filter (fun x ↦ c < rank x)
  let L := rankLayer n c
  have hd (x) (hx : x ∈ D) : rank x ≤ a := by
    obtain ⟨hxb, hxc⟩ := mem_filter.mp hx
    have hh := gap_empty_of_full_layer (r := a) (by omega : k ≤ n) (by omega) (by omega)
      (fun y hy ↦ hfull y (by omega)) hsep hxb
    omega
  have hu (x) (hx : x ∈ U) : 3 * n - b ≤ rank x := by
    obtain ⟨hxb, hxc⟩ := mem_filter.mp hx
    have hfull' (y : Cube n 3) (hy : rank y = b + 3 * k + 1) : y ∈ reflectFinset B := by
      apply mem_reflectFinset_iff.mpr
      apply hfull
      rw [rank_reflect]
      omega
    have href : reflect x ∈ reflectFinset B := by simpa using hxb
    have hh := gap_empty_of_full_layer (r := b) (by omega : k ≤ n) (by omega) (by omega)
      hfull' (kSeparated_reflectFinset hsep) href
    rw [rank_reflect] at hh
    omega
  have d := lower_tail_bound D ha (by omega) hd (fun hx hy ↦
    hsep (mem_filter.mp hx).1 (mem_filter.mp hy).1)
  have u := upper_tail_bound U hb (by omega) hu (fun hx hy ↦
    hsep (mem_filter.mp hx).1 (mem_filter.mp hy).1)
  have beq : B = D ∪ L ∪ U := by
    ext x
    simp only [D, L, U, mem_union, mem_filter, mem_rankLayer]
    constructor
    · intro hx
      rcases lt_trichotomy (rank x) c with hl | he | hg
      · exact Or.inl (Or.inl ⟨hx, hl⟩)
      · exact Or.inl (Or.inr he)
      · exact Or.inr ⟨hx, hg⟩
    · rintro ((⟨hx, _⟩ | he) | ⟨hx, _⟩)
      · exact hx
      · exact hfull _ he
      · exact hx
  have dL : Disjoint D L := disjoint_left.mpr (fun _ hx hy ↦
    (mem_filter.mp hx).2.ne (mem_rankLayer.mp hy))
  have dU : Disjoint (D ∪ L) U := by
    apply disjoint_left.mpr
    intro x hx hy
    have hg := (mem_filter.mp hy).2
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).2.asymm hg
    · exact hg.ne' (mem_rankLayer.mp h)
  have cb : B.card = D.card + L.card + U.card := by
    calc
      B.card = (D ∪ L ∪ U).card := congrArg card beq
      _ = _ := by rw [card_union_of_disjoint dU, card_union_of_disjoint dL]
  let F := rankLayer n a ∪ L ∪ rankLayer n (3 * n - b)
  have dL' : Disjoint (rankLayer n a) L := by
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_rankLayer.mp hx
    have := mem_rankLayer.mp hy
    omega
  have dU' : Disjoint (rankLayer n a ∪ L) (rankLayer n (3 * n - b)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_rankLayer.mp hy
    rcases mem_union.mp hx with hh | hh <;> have := mem_rankLayer.mp hh <;> omega
  have cf : F.card = (rankLayer n a).card + L.card + (rankLayer n (3 * n - b)).card := by
    unfold F
    rw [card_union_of_disjoint dU', card_union_of_disjoint dL']
  have sub : F ⊆ A := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with hh | hh
    · rcases mem_union.mp hh with h | h
      · rw [mem_rankLayer.mp h, show c = a + (3 * k + 1) by omega]
        simp [Nat.ModEq]
      · rw [mem_rankLayer.mp h]
    · rw [mem_rankLayer.mp hh, show 3 * n - b = c + (3 * k + 1) by omega]
      simp [Nat.ModEq]
  have lower := d.1
  have upper := u.1
  have inc := card_le_card sub
  refine ⟨by change B.card ≤ A.card; omega, ?_⟩
  intro eq
  change B.card = A.card at eq
  have hD := d.2 (by omega)
  have hU := u.2 (by omega)
  calc
    B = D ∪ L ∪ U := beq
    _ = F := by rw [hD, hU]
    _ = A := eq_of_subset_of_card_le sub (by omega)

/-- Conditional cardinality and uniqueness for either middle rank. The
dimension hypotheses can also be written `2k < n ≤ floor((8k+2)/3)`. -/
theorem full_middle_rigidity {n k c : ℕ} (B : Finset (Cube n 3))
    (hn : 2 * k < n) (hwidth : 3 * n ≤ 8 * k + 2)
    (hmid₁ : 2 * c ≤ 3 * n + 1) (hmid₂ : 3 * n ≤ 2 * c + 1)
    (hfull : ∀ x, rank x = c → x ∈ B) (hsep : KSeparated (B : Set (Cube n 3)) k) :
    let A := univ.filter (fun x : Cube n 3 ↦ rank x ≡ c [MOD 3 * k + 1])
    B.card ≤ A.card ∧ (B.card = A.card → B = A) := by
  apply three_layer_rigidity (a := c - (3 * k + 1)) (b := 3 * n - c - (3 * k + 1)) B
    hn (by omega) (by omega) (by omega) (by omega) hmid₁ hmid₂ hfull hsep

end WeightedChains.DThree
