import WeightedChains.DThree.ResidueEdits
import WeightedChains.DThree.SeparatingCoordinates

/-! Sectionwise lower bounds for the number of missing members of a residue
after inserting several labelled outsiders. -/
namespace WeightedChains.DThree.ExchangeMajority
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section
variable {n k : ℕ}

/-- Missing words that agree with x on the specified coordinates. -/
def matching (H : Finset (Word n)) (x : Word n) (S : Finset (Fin n)) :=
  H.filter fun y ↦ ∀ i ∈ S, x i=y i

/-- Fixing S leaves n−|S| free digits. At least n−|S|−k+1 holes
have the same fixed digits as an outsider. -/
theorem matching_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r)
    (S : Finset (Fin n)) (room : k+S.card ≤ n) :
    n-k+1 ≤ (matching (family n k r \ B) x S).card + S.card := by
  have sc : Sᶜ.card=n-S.card := by simp [card_compl]
  have cost := ResidueEdits.local_holes B sep r inside out Sᶜ (sc ▸ (by omega))
  have sub : ((family n k r \ B).filter (fun y ↦ differingCoordinates x y ⊆ Sᶜ)) ⊆
      matching (family n k r \ B) x S := by
    intro z hz; obtain ⟨hole,free⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hole,fun i hi ↦ ?_⟩
    by_contra eq
    exact (mem_compl.mp (free (mem_filter.mpr ⟨mem_univ _,eq⟩))) hi
  have le := card_le_card sub
  omega

/-- Each coordinate value of an outsider occurs at least n−k times
among the holes of the target residue. -/
theorem coordinate_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x : Word n} (inside : x ∈ B) (out : x ∉ family n k r) (i : Fin n) :
    n-k ≤ ((family n k r \ B).filter (fun y ↦ x i=y i)).card := by
  by_cases hk : k < n
  · have h := matching_holes B sep r inside out {i} (by simpa using hk)
    simpa [matching] using h
  · omega

/-- Joint bound for disjoint cylinders around a selection of outsiders. -/
theorem cylinder_budget (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) (X : Finset (Word n)) (out : X ⊆ B \ family n k r)
    (S : Word n → Finset (Fin n)) (room : ∀ x ∈ X, k+(S x).card ≤ n)
    (dist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i ∈ S x, i ∈ S y ∧ x i ≠ y i) :
    X.card*(n-k+1) ≤ (family n k r \ B).card + ∑ x ∈ X, (S x).card := by
  classical
  let H := family n k r \ B
  let C (x : Word n) := matching H x (S x)
  have dis : (X : Set (Word n)).PairwiseDisjoint C := by
    intro x hx y hy ne; apply Finset.disjoint_left.mpr
    intro w wx wy
    obtain ⟨i,ix,iy,une⟩ := dist x hx y hy ne
    exact une (((mem_filter.mp wx).2 i ix).trans ((mem_filter.mp wy).2 i iy).symm)
  have sub : X.biUnion C ⊆ H := by
    intro z hz; obtain ⟨_,_,inside⟩ := mem_biUnion.mp hz; exact (mem_filter.mp inside).1
  have tot := card_le_card sub
  rw [card_biUnion dis] at tot
  have h := sum_le_sum (s:=X) (f:=fun _ ↦ n-k+1) (g:=fun x ↦ (C x).card+(S x).card) (fun x hx ↦
    matching_holes B sep r (mem_sdiff.mp (out hx)).1 (mem_sdiff.mp (out hx)).2 (S x) (room x hx))
  calc
    _ = ∑ _x ∈ X, (n-k+1) := by simp
    _ ≤ ∑ x ∈ X, ((C x).card + (S x).card) := h
    _ = _ := sum_add_distrib
    _ ≤ _ := Nat.add_le_add_right tot _

/-- Different fixed-coordinate patterns force disjoint sets of holes. -/
theorem projection_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) (S : Finset (Fin n)) (room : k+S.card ≤ n) :
    (n-S.card-k+1) * ((B \ family n k r).image (fun x (i : ↥S) ↦ x i)).card ≤
      (family n k r \ B).card := by
  classical
  let X := B \ family n k r
  let H := family n k r \ B
  let f (x : Word n) (i : ↥S) := x i
  let P := X.image f
  have exists_rep (p : ↥P) : ∃ x ∈ X, f x=p.val := mem_image.mp p.property
  choose rep hreps hread using exists_rep
  let C (p : ↥P) := matching H (rep p) S
  have cost (p : ↥P) : n-S.card-k+1 ≤ (C p).card := by
    have g := matching_holes B sep r (mem_sdiff.mp (hreps p)).1 (mem_sdiff.mp (hreps p)).2 S room
    change _ ≤ (C p).card+S.card at g; omega
  have dis : ((univ : Finset ↥P) : Set ↥P).PairwiseDisjoint C := by
    intro p _ q _ ne; apply disjoint_left.mpr; intro w wp wq
    apply ne; apply Subtype.ext; rw [← hread p,← hread q]
    funext i; exact ((mem_filter.mp wp).2 i i.property).trans ((mem_filter.mp wq).2 i i.property).symm
  have sub : (univ : Finset ↥P).biUnion C ⊆ H := by
    intro z hz; obtain ⟨_,_,inside⟩ := mem_biUnion.mp hz; exact (mem_filter.mp inside).1
  have h := (sum_le_sum (s:=univ) (fun p _ ↦ cost p)).trans ((card_biUnion dis).symm.le.trans (card_le_card sub))
  change (n-S.card-k+1)*P.card ≤ H.card
  simpa [Nat.mul_comm] using h

/-- Two different outsiders require disjoint sets of at least n−k holes. -/
theorem two_outsiders (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {x y : Word n} (hx : x ∈ B \ family n k r) (hy : y ∈ B \ family n k r)
    (ne : x ≠ y) : 2*(n-k) ≤ (family n k r \ B).card := by
  obtain ⟨i,di⟩ := Function.ne_iff.mp ne
  let H := family n k r \ B
  let C (w : Word n) := H.filter fun z ↦ w i=z i
  have dis : Disjoint (C x) (C y) := disjoint_left.mpr fun w hx hy ↦
    di ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have sub : C x ∪ C y ⊆ H := union_subset (filter_subset ..) (filter_subset ..)
  have tot := card_le_card sub
  rw [card_union_of_disjoint dis] at tot
  have h₁ : n-k ≤ (C x).card := coordinate_holes B sep r (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 i
  have h₂ : n-k ≤ (C y).card := coordinate_holes B sep r (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 i
  change _ ≤ H.card; omega

/-- Any selection of m outsiders forces the indicated lower bound on holes.
The decision tree distinguishing the chosen outsiders fixes at most
m(m+1)/2−1 coordinates in total over its leaves. -/
theorem adaptive_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) {m : ℕ} (pos : 1 ≤ m) (room : k+m ≤ n+1)
    (num : m ≤ (B \ family n k r).card) :
    2*(m*(n-k+1))+2 ≤ 2*(family n k r \ B).card + m*(m+1) := by
  obtain ⟨X,sub,size⟩ := exists_subset_card_eq num
  have nonempty : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨S,depth,dist,work⟩ := separating_supports X nonempty
  have space (x) (hx : x∈X) : k+(S x).card ≤ n := by have := depth x hx; omega
  have budget := cylinder_budget B sep r X sub S space dist
  rw [size] at budget work
  let D := ∑ x ∈ X, (S x).card
  change 2*D ≤ m*(m+1)-2 at work
  change m*(n-k+1) ≤ (family n k r \ B).card + D at budget
  have mm : 2 ≤ m*(m+1) := by nlinarith
  omega

/-- Once at least n−k outsiders are present, the total number of holes
strictly exceeds the binomial coefficient choose(n−k+1,2). -/
theorem quadratic_holes (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) (hk : k < n) (many : n-k ≤ (B \ family n k r).card) :
    (n-k+1).choose 2 < (family n k r \ B).card := by
  have h := adaptive_holes B sep r (m:=n-k) (by omega) (by omega) many
  rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (n-k+1)]
  omega

/-- A nontrivial edit of an ordinary phase inserting no more than
choose(n−k+1,2) words is strictly smaller than its starting phase. -/
theorem quadratic_exchange (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (r : Phase k) (hk : k < n) (changed : B ≠ family n k r)
    (few : (B \ family n k r).card ≤ (n-k+1).choose 2) :
    B.card < (family n k r).card := by
  by_cases h : (B \ family n k r).card ≤ n-k
  · exact ResidueEdits.small_exchange B sep hk.le r changed h
  have more := quadratic_holes B sep r hk (by omega)
  have inside := card_sdiff_add_card_inter B (family n k r)
  have holes := card_sdiff_add_card_inter (family n k r) B
  rw [inter_comm] at holes; omega


end
end WeightedChains.DThree.ExchangeMajority
