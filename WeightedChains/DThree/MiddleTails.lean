import WeightedChains.DThree.MiddleRigidity
import WeightedChains.DThree.TailMatching

/-!
# Rigidity given a full central layer

For `2k < n ≤ 4k`, a largest separated family among
those containing a specified full middle layer is uniquely determined.
-/

namespace WeightedChains.DThree

open WeightedChains.Cube Finset

/-- A full layer separates the lower tail when the rank and dimension
leave room to raise a word in the intervening gap. -/
theorem below_full_layer {n k a : ℕ} (B : Finset (Cube n 3)) (hn : 2*k < n)
    (ha : a ≤ 3*k) (hroom : a+k < n) (hmid : 2*(a+3*k+1) ≤ 3*n+1)
    (hfull : ∀ x, rank x = a+3*k+1 → x ∈ B) (hsep : KSeparated (B : Set (Cube n 3)) k) :
    let S := B.filter (fun x ↦ rank x < a+3*k+1)
    S.card ≤ (rankLayer n a).card ∧ (S.card = (rankLayer n a).card → S = rankLayer n a) := by
  apply TailMatching.boundary_rigidity hn (by omega)
  · intro x y hx hy
    exact hsep (mem_filter.mp hx).1 (mem_filter.mp hy).1
  · intro x hx
    obtain ⟨hxb,hr⟩ := mem_filter.mp hx
    exact (gap_empty_of_full_layer (by omega) hmid hroom hfull hsep hxb).resolve_right hr.not_ge

private theorem three_layer_rigidity {n k c a b : ℕ} (B : Finset (Cube n 3))
    (hn : 2 * k < n) (ha : a ≤ 3*k) (hb : b ≤ 3*k) (hra : a+k < n) (hrb : b+k < n)
    (hca : c = a + 3 * k + 1) (hcb : 3 * n - c = b + 3 * k + 1)
    (hmid₁ : 2 * c ≤ 3 * n + 1) (hmid₂ : 3 * n ≤ 2 * c + 1)
    (hfull : ∀ x, rank x = c → x ∈ B) (hsep : KSeparated (B : Set (Cube n 3)) k) :
    let A := univ.filter (fun x : Cube n 3 ↦ rank x ≡ c [MOD 3 * k + 1])
    B.card ≤ A.card ∧ (B.card = A.card → B = A) := by
  let A := univ.filter (fun x : Cube n 3 ↦ rank x ≡ c [MOD 3 * k + 1])
  let D := B.filter (fun x ↦ rank x < c)
  let U := B.filter (fun x ↦ c < rank x)
  let L := rankLayer n c
  have d : D.card ≤ (rankLayer n a).card ∧ (D.card = (rankLayer n a).card → D = rankLayer n a) := by
    simpa only [D,hca] using below_full_layer B hn ha hra (by omega) (hca ▸ hfull) hsep
  have upperFull (y : Cube n 3) (hy : rank y = b+3*k+1) : y ∈ reflectFinset B := by
    apply mem_reflectFinset_iff.mpr
    apply hfull
    rw [rank_reflect]
    omega
  have u' := below_full_layer (reflectFinset B) hn hb hrb (by omega) upperFull
    (kSeparated_reflectFinset hsep)
  have reflected : (reflectFinset B).filter (fun x ↦ rank x < b+3*k+1) = reflectFinset U := by
    ext x
    simp only [mem_filter,mem_reflectFinset_iff,U,rank_reflect]
    have := rank_le x
    constructor <;> rintro ⟨h,j⟩ <;> exact ⟨h,by omega⟩
  dsimp only at u'
  rw [reflected,card_reflectFinset] at u'
  have reflLayer := reflect_rankLayer (n := n) (s := b) (by omega)
  have layerCard : (rankLayer n (3*n-b)).card = (rankLayer n b).card := by
    rw [← reflLayer,card_reflectFinset]
  have u : U.card ≤ (rankLayer n (3*n-b)).card ∧
      (U.card = (rankLayer n (3*n-b)).card → U = rankLayer n (3*n-b)) := by
    refine ⟨by rw [layerCard]; exact u'.1,fun h ↦ ?_⟩
    rw [layerCard] at h
    simpa only [reflectFinset_reflectFinset,reflLayer] using congrArg reflectFinset (u'.2 h)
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

/-- For every separation and every dimension strictly above twice and at
most four times the separation, retaining a full middle layer forces its
central residue to be the unique largest eligible family. -/
theorem full_middle_rigidity_four_k {n k c : ℕ} (B : Finset (Cube n 3))
    (hn : 2*k < n) (hwidth : n ≤ 4*k)
    (hmid₁ : 2*c ≤ 3*n+1) (hmid₂ : 3*n ≤ 2*c+1)
    (hfull : ∀ x, rank x = c → x ∈ B) (hsep : KSeparated (B : Set (Cube n 3)) k) :
    let A := univ.filter (fun x : Cube n 3 ↦ rank x ≡ c [MOD 3*k+1])
    B.card ≤ A.card ∧ (B.card = A.card → B = A) := by
  apply three_layer_rigidity (a := c-(3*k+1)) (b := 3*n-c-(3*k+1)) B hn
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hmid₁ hmid₂ hfull hsep

end WeightedChains.DThree
