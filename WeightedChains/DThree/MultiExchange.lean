import WeightedChains.DThree.LayerExchange
import WeightedChains.DThree.TailMatching

/-! Layer exchanges with several possible units of displacement. -/

namespace WeightedChains.DThree.MultiExchange
open WeightedChains.Cube WeightedChains.LargeK Finset

private theorem triangle {n d : ℕ} (x y z : Cube n d) :
    hammingDistance x z ≤ hammingDistance x y + hammingDistance y z := by
  apply (card_le_card ?_).trans (card_union_le (differingCoordinates x y) (differingCoordinates y z))
  intro i hi
  have ne := (mem_filter.mp hi).2
  by_cases he : x i = y i
  · apply mem_union_right
    exact mem_filter.mpr ⟨mem_univ _,fun h ↦ ne (he.trans h)⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)

/-- A set on one level below the upper middle admits an injective upward
move to any intervening level on its symmetric chains. -/
private theorem raise_level {n p R : ℕ} (U : Finset (Cube n 3))
    (ranks : ∀ y ∈ U, rank y = p) (le : p ≤ R) (mid : 2*R ≤ 3*n+1) :
    ∃ V : Finset (Cube n 3), U.card = V.card ∧
      ∀ z ∈ V, ∃ y ∈ U, y ≤ z ∧ rank z = R := by
  classical
  let T := cubeSCD n 3
  have ex (y : Cube n 3) (hy : y ∈ U) :
      ∃ z, (T.encode z).1 = (T.encode y).1 ∧ y ≤ z ∧ rank z = R := by
    apply TailMatching.raise_on_chain T y ((ranks y hy) ▸ le)
    have hh := T.symmetric (T.encode y).1
    omega
  let f (y : Cube n 3) := if hy : y ∈ U then (ex y hy).choose else y
  have prop (y : Cube n 3) (hy : y ∈ U) :
      (T.encode (f y)).1 = (T.encode y).1 ∧ y ≤ f y ∧ rank (f y) = R := by
    simpa [f,hy] using (ex y hy).choose_spec
  have inj : Set.InjOn f (U : Set (Cube n 3)) := by
    intro x hx y hy eq
    have same : (T.encode x).1 = (T.encode y).1 := by
      rw [← (prop x hx).1, eq, (prop y hy).1]
    by_contra ne
    rcases T.comparable_of_same_chain same with h | h
    · have := rank_strictMono h ne
      rw [ranks x hx,ranks y hy] at this
      omega
    · have := rank_strictMono h (Ne.symm ne)
      rw [ranks x hx,ranks y hy] at this
      omega
  refine ⟨U.image f,(card_image_of_injOn inj).symm,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact ⟨y,hy,(prop y hy).2⟩

/-- Moving a single rank of insertions towards the middle costs strictly
more deletions in the two bounding ranks. The upward move uses complete
zero-to-three changes followed by a short symmetric-chain segment. -/
theorem strict_loss {n k r j : ℕ} (hk : 2 ≤ k) (hj : 0 < j) (hj' : j ≤ k) (hne : j ≠ 2)
    (mid : 2*(r+3*k+1) ≤ 3*n+1) (A B : Finset (Cube n 3))
    (layers : ∀ y, rank y = r ∨ rank y = r+3*k+1 → y ∈ A)
    (sep : KSeparated (B : Set (Cube n 3)) k) (newpts : (B \ A).Nonempty)
    (hr : ∀ x ∈ B \ A, rank x = r+j) : B.card < A.card := by
  classical
  let t := (3*k+1-j)/3
  let b := (3*k+1-j)%3
  have decomp : r+j+3*t+b = r+3*k+1 := by dsimp [t,b]; omega
  have budget : t+b ≤ k := by dsimp [t,b]; omega
  have balance : 2*(r+j) + 4*t + j < 3*n := by dsimp [t]; omega
  obtain ⟨U,D,count,up,down⟩ := multi_flip_expansion (B \ A) newpts hr
    (show 0 < t by dsimp [t]; omega) hj balance
  obtain ⟨V,vc,lifted⟩ := raise_level U (fun y hy ↦ (up y hy).choose_spec.2.2.1)
    (show r+j+3*t ≤ r+3*k+1 by omega) mid
  have vrank (z) (hz : z ∈ V) : rank z = r+3*k+1 := (lifted z hz).choose_spec.2.2
  have drank (y) (hy : y ∈ D) : rank y = r := by
    have := (down y hy).choose_spec.2.2.1
    omega
  have sub : V ∪ D ⊆ A \ B := by
    intro z hz
    rcases mem_union.mp hz with hv | hd
    · obtain ⟨y,hy,hyz,rz⟩ := lifted z hv
      obtain ⟨x,hx,hxy,ry,xy⟩ := up y hy
      refine mem_sdiff.mpr ⟨layers z (Or.inr rz),fun hzb ↦ ?_⟩
      have rx := hr x hx
      have neq : x ≠ z := fun eq ↦ by rw [eq] at rx; omega
      have gt := sep (mem_sdiff.mp hx).1 hzb (hxy.trans hyz) neq
      have dist := triangle x y z
      have yz := distance_le_rank_sub hyz
      omega
    · obtain ⟨x,hx,hzx,rz,dist⟩ := down z hd
      refine mem_sdiff.mpr ⟨layers z (Or.inl (drank _ hd)),fun hzb ↦ ?_⟩
      have rx := hr x hx
      have neq : z ≠ x := fun eq ↦ by rw [eq] at rz; omega
      have gt := sep hzb (mem_sdiff.mp hx).1 hzx neq
      omega
  have disj : Disjoint V D := disjoint_left.mpr (fun z hv hd ↦ by
    have := vrank z hv
    have := drank z hd
    omega)
  have sz := card_le_card sub
  rw [card_union_of_disjoint disj] at sz
  have a := card_sdiff_add_card_inter A B
  have d := card_sdiff_add_card_inter B A
  rw [inter_comm] at a
  omega

end WeightedChains.DThree.MultiExchange
