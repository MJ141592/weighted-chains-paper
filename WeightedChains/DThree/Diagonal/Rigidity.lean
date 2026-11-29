import WeightedChains.DThree.Diagonal.MiddleEdges
import WeightedChains.ResidueSymmetry

/-! How a middle cut with no missed edge determines the entire extremal family. -/

namespace WeightedChains.DThree.Diagonal

open WeightedChains.Cube Finset

private theorem rank_modular {n : ℕ} (x y : Word n) :
    rank (x ⊓ y) + rank (x ⊔ y) = rank x + rank y := by
  unfold rank
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change min (x i).val (y i).val + max (x i).val (y i).val = _
  omega

/-- Unit transfers join any two words of the same rank through common upper neighbors. -/
theorem same_on_layer {n c : ℕ} (p : Word n → Prop)
    (step : ∀ x z u : Word n, rank x = c → rank z = c → rank u = c+1 →
      x ≤ u → z ≤ u → (p x ↔ p z))
    (x y : Word n) (hx : rank x = c) (hy : rank y = c) : p x ↔ p y := by
  generalize ha : rank x - rank (x ⊓ y) = a
  induction a generalizing x with
  | zero =>
    have hinf : x ⊓ y = x := by
      by_contra hn
      have := rank_strictMono (inf_le_left : x ⊓ y ≤ x) hn
      omega
    have hxy : x ≤ y := hinf ▸ (inf_le_right : x ⊓ y ≤ y)
    have he : x = y := by by_contra hn; have := rank_strictMono hxy hn; omega
    rw [he]
  | succ a ih =>
    let l := x ⊓ y
    change rank x - rank l = a+1 at ha
    obtain ⟨v,hlv,hvx,hv⟩ := exists_at_offset (show l ≤ x from inf_le_left) a (by omega)
    obtain ⟨t,hlt,hty,ht⟩ := exists_at_offset (show l ≤ y from inf_le_right) 1 (by omega)
    have hly : v ⊓ y = l := le_antisymm (inf_le_inf_right _ hvx) (le_inf hlv inf_le_right)
    have hxt : x ⊓ t = l := le_antisymm (inf_le_inf_left _ hty) (le_inf inf_le_left hlt)
    have hvt : v ⊓ t = l := le_antisymm ((inf_le_inf_right _ hvx).trans hxt.le) (le_inf hlv hlt)
    let z := v ⊔ t
    let u := x ⊔ t
    have hz : rank z = c := by have h := rank_modular v t; rw [hvt] at h; dsimp [z]; omega
    have hu : rank u = c+1 := by have h := rank_modular x t; rw [hxt] at h; dsimp [u]; omega
    have hzy : z ⊓ y = t := by
      change (v ⊔ t) ⊓ y = t
      rw [inf_sup_right,hly,inf_eq_left.mpr hty,sup_eq_right.mpr hlt]
    exact (step x z u hx hz hu le_sup_left (sup_le_sup_right hvx t)).trans
      (ih z hz (by rw [hz,hzy,ht]; omega))

theorem full_middle_of_no_missed {n k c : ℕ} (hk : 0 < k) {B : Finset (Word n)}
    (hB : KSeparated (B : Set (Word n)) k) (hE : missed c B = ∅) :
    (∀ x : Word n, rank x = c → x ∈ B) ∨ (∀ y : Word n, rank y = c+1 → y ∈ B) := by
  classical
  have edge {x y : Word n} (hx : rank x = c) (hy : rank y = c+1) (hle : x ≤ y) :
      x ∈ B ↔ y ∉ B := by
    refine ⟨excluded_edge_endpoint hk hB hle hx hy,fun hn ↦ ?_⟩
    by_contra h
    have he := mem_missed.mpr ⟨hx,hy,hle,h,hn⟩
    rw [hE] at he
    exact notMem_empty _ he
  by_cases all : ∀ x : Word n, rank x = c → x ∈ B
  · exact Or.inl all
  right
  push Not at all
  obtain ⟨a,ha,hna⟩ := all
  intro y hy
  have hb : rank (⊥ : Word n) = 0 := by change (∑ _ : Fin n, (0 : ℕ)) = 0; simp
  obtain ⟨x,_,hxy,hx⟩ := exists_at_offset (bot_le : (⊥ : Word n) ≤ y) c (by omega)
  rw [hb,zero_add] at hx
  have hax := same_on_layer (· ∈ B) (fun x z u r1 r2 r3 hx' hz' ↦
    (edge r1 r3 hx').trans (edge r2 r3 hz').symm) a x ha hx
  by_contra hn
  exact hna (hax.mpr ((edge hx hy hxy).mpr hn))

/-- On the first diagonal the absence of missed middle edges suffices for the
full cardinality bound and the two equality cases, for every k ≥ 2. -/
theorem of_no_missed {n k : ℕ} (hn : n = 2*k+1) (hk : 2 ≤ k) (B : Finset (Word n))
    (hB : KSeparated (B : Set (Word n)) k) (hE : missed (3*k+1) B = ∅) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  have lo : lowerMiddleRank n 3 = 3*k+1 := by unfold lowerMiddleRank; omega
  have hi : upperMiddleRank n 3 = 3*k+1+1 := by unfold upperMiddleRank; rw [lo]; omega
  have symm := card_lowerResidueFinset_eq_card_upperResidueFinset n 3 k
  have back : B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k →
      B.card = (lowerResidueFinset n 3 k).card := by rintro (rfl|rfl); rfl; exact symm.symm
  rcases full_middle_of_no_missed (by omega : 0 < k) hB hE with hl | hu
  · have ht := full_middle_rigidity (c := 3*k+1) B (by omega) (by omega) (by omega) (by omega) hl hB
    have hh : lowerResidueFinset n 3 k = univ.filter
        (fun x : Word n ↦ rank x ≡ 3*k+1 [MOD 3*k+1]) := by
      unfold lowerResidueFinset; rw [lo]
    rw [← hh] at ht
    exact ⟨ht.1,fun h ↦ Or.inl (ht.2 h),back⟩
  · have ht := full_middle_rigidity (c := 3*k+1+1) B (by omega) (by omega) (by omega) (by omega) hu hB
    have hh : upperResidueFinset n 3 k = univ.filter
        (fun x : Word n ↦ rank x ≡ 3*k+1+1 [MOD 3*k+1]) := by
      unfold upperResidueFinset; rw [hi]
    rw [← hh] at ht
    exact ⟨ht.1.trans symm.ge,fun h ↦ Or.inr (ht.2 (h.trans symm)),back⟩

end WeightedChains.DThree.Diagonal
