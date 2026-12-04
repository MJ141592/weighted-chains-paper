import WeightedChains.DThree.TwoDiagonals.Holes
import WeightedChains.DThree.PathPolynomial.Main

/-! Classification of all maximum labelled families for n ≤ 2k+2. -/

namespace WeightedChains.DThree.TwoDiagonals
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section

private theorem rev_paired {n : ℕ} {x : Word n} (h : Paired x) : Paired (reflect x) := by
  obtain ⟨f,fa,fb⟩ := h
  let g : Face n := ⟨f.i,f.j,f.ne,f.b,f.a,by have := f.sum; omega⟩
  refine ⟨g,?_,?_⟩
  · apply Fin.ext; rw [reflect_apply,fa]; change 3-f.a.val=f.b.val; have := f.sum; omega
  · apply Fin.ext; rw [reflect_apply,fb]; change 3-f.b.val=f.a.val; have := f.sum; omega

private theorem gap {n k r : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k) (room : n+2 ≤ 4*k)
    (lo : 3*n ≤ 2*r+1) (hi : 2*r ≤ 3*n+1)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (pin : ∀ x, rank x=r → Paired x → x ∈ B) {x : Word n} (mem : x ∈ B) (below : rank x < r) :
    rank x+3*k < r := by
  by_contra! inside
  have dimension := dimension_le_rank_add_zeros x
  obtain ⟨y,le,ry,dist⟩ := reachable_rank (k := min k n) (R := r) x (by omega) below.le
    (by omega) (by omega) (by omega)
  obtain ⟨z,xz,rz,dz,paired⟩ := accessible_pair_of_room hk hn room le
    (by omega) (by omega) (by omega) (by omega)
  exact dz.not_gt (sep mem (pin z (by omega) paired) xz (fun e ↦ by rw [e] at below; omega))

/-- If the central residue gives the cardinality bound, an extremizer
containing every paired word of a middle rank contains that entire rank.
The open rank gaps of width `3 * k` on both sides are empty. -/
theorem filled_of_paired {n k r : ℕ} (hn : 5 ≤ n) (hk : 2 ≤ k) (room : n+2 ≤ 4*k)
    (lo : 3*n ≤ 2*r+1) (hi : 2*r ≤ 3*n+1)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (eq : B.card=(lowerResidueFinset n 3 k).card) (pin : ∀ x, rank x=r → Paired x → x ∈ B)
    (upper : ∀ G : Finset (Word n), KSeparated (G : Set (Word n)) k →
      G.card ≤ (lowerResidueFinset n 3 k).card) :
    (∀ x : Word n, rank x=r → x ∈ B) ∧
    (∀ x ∈ B, rank x ≠ r → rank x+3*k<r ∨ r+3*k<rank x) := by
  have outside (x) (m : x ∈ B) (ne : rank x ≠ r) : rank x+3*k<r ∨ r+3*k<rank x := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact Or.inl (gap hn hk room lo hi B sep pin m h)
    · have rx := rank_le x
      have rp (z : Word n) (rz : rank z=n*3-r) (pz : Paired z) : z ∈ reflectFinset B := by
        apply mem_reflectFinset_iff.mpr
        apply pin _ _ (rev_paired pz)
        rw [rank_reflect]; omega
      have q := gap (r := n*3-r) hn hk room (by omega) (by omega) (reflectFinset B)
        (kSeparated_reflectFinset sep) rp (x := reflect x)
        (mem_reflectFinset_iff.mpr (by simpa only [reflect_reflect] using m))
        (by rw [rank_reflect]; omega)
      rw [rank_reflect] at q; omega
  let L := rankLayer n r
  have comb : KSeparated ((B ∪ L : Finset (Word n)) : Set (Word n)) k := by
    intro x y hx hy le ne
    have lr := rank_strictMono le ne
    have steps := rank_sub_le_hammingDistance_mul x y le
    rcases mem_union.mp hx with xb | xm <;> rcases mem_union.mp hy with yb | ym
    · exact sep xb yb le ne
    · have ry := mem_rankLayer.mp ym
      have out := outside x xb (by omega); omega
    · have rx := mem_rankLayer.mp xm
      have out := outside y yb (by omega); omega
    · have rx := mem_rankLayer.mp xm; have ry := mem_rankLayer.mp ym; omega
  have inc : B ⊆ B ∪ L := subset_union_left
  have bound := upper (B ∪ L) comb
  have same := eq_of_subset_of_card_le inc (by omega : (B ∪ L).card ≤ B.card)
  refine ⟨fun x rx ↦ ?_,outside⟩
  rw [same]
  exact mem_union_right _ (mem_rankLayer.mpr rx)

private theorem close_mod {a b M : ℕ} (left : a < b+M) (right : b < a+M) :
    a ≡ b [MOD M] ↔ a=b := by
  refine ⟨fun h ↦ ?_,fun h ↦ h ▸ Nat.ModEq.refl _⟩
  by_contra ne
  rcases lt_or_gt_of_ne ne with l | l
  · have dv := (Nat.modEq_iff_dvd' l.le).mp h
    have := Nat.le_of_dvd (by omega) dv; omega
  · have dv := (Nat.modEq_iff_dvd' l.le).mp h.symm
    have := Nat.le_of_dvd (by omega) dv; omega

private theorem base {n k : ℕ} (hn : 2 ≤ n) (small : n ≤ 4) (hk : 2 ≤ k) : CentralOnly n k := by
  have both (r : ℕ) (l : 3*n ≤ 2*r+1) (u : 2*r ≤ 3*n+1) :
      (univ.filter (fun x : Word n ↦ rank x ≡ r [MOD 3*k+1])) =
        (univ.filter (fun x : Word n ↦ rank x ≡ r [MOD 3*2+1])) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    have mx := rank_le x
    exact (close_mod (by omega) (by omega)).trans (close_mod (by omega) (by omega)).symm
  have l : lowerResidueFinset n 3 k=lowerResidueFinset n 3 2 := both _
    (by dsimp [lowerMiddleRank]; omega) (by dsimp [lowerMiddleRank]; omega)
  have u : upperResidueFinset n 3 k=upperResidueFinset n 3 2 := both _
    (by dsimp [upperMiddleRank,lowerMiddleRank]; omega) (by dsimp [upperMiddleRank,lowerMiddleRank]; omega)
  intro B sep eq
  have weak : KSeparated (B : Set (Word n)) 2 := fun hx hy le ne ↦ hk.trans_lt (sep hx hy le ne)
  rw [l] at eq
  rw [l,u]
  exact (PathPolynomial.two_cardinality_and_uniqueness hn B weak).2.mp eq

theorem central_only {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (lim : n ≤ 2*k+2) : CentralOnly n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 4
    · exact base hn small hk
    obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
    intro B sep eq
    obtain ⟨r,mid,pin⟩ := pinned_middle hk (by omega) lim B sep eq
      (ih (m+1) (by omega) (by omega) (by omega))
    have lo : 3*(m+3) ≤ 2*r+1 := by
      rcases mid with e | e <;> dsimp [upperMiddleRank,lowerMiddleRank] at e <;> omega
    have hi : 2*r ≤ 3*(m+3)+1 := by
      rcases mid with e | e <;> dsimp [upperMiddleRank,lowerMiddleRank] at e <;> omega
    obtain ⟨full,out⟩ := filled_of_paired (by omega) hk (by omega) lo hi B sep eq pin
      (cardinality (by omega) lim)
    let A := univ.filter (fun x : Word (m+3) ↦ rank x ≡ r [MOD 3*k+1])
    have size : B.card=A.card := by
      rcases mid with e | e
      · simpa [A,e,lowerResidueFinset] using eq
      · simpa [A,e,upperResidueFinset] using eq.trans (card_lowerResidueFinset_eq_card_upperResidueFinset ..)
    have result : B=A := by
      by_cases large : 2*k < m+3
      · exact (full_middle_rigidity_four_k B large (by omega) hi lo full sep).2 size
      · apply eq_of_subset_of_card_le _ size.ge
        intro x hx
        have rx := rank_le x
        have hit : rank x=r := by
          by_contra outside
          have := out x hx outside; omega
        apply mem_filter.mpr
        exact ⟨mem_univ _,hit ▸ Nat.ModEq.refl _⟩
    rcases mid with e | e
    · exact Or.inl (by simpa [A,e,lowerResidueFinset] using result)
    · exact Or.inr (by simpa [A,e,upperResidueFinset] using result)

/-- The conjectured size and both directions of the equality classification
hold uniformly through the first two diagonals beyond twice the separation. -/
theorem cardinality_and_uniqueness {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (lim : n ≤ 2*k+2)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
    (B.card = (lowerResidueFinset n 3 k).card ↔
      B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  refine ⟨cardinality (by omega) lim B sep,central_only hn hk lim B sep,?_⟩
  rintro (rfl | rfl)
  · rfl
  · exact (card_lowerResidueFinset_eq_card_upperResidueFinset ..).symm

end
end WeightedChains.DThree.TwoDiagonals
