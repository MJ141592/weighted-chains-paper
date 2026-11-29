import WeightedChains.DThree.PathPolynomial.Fibres
import WeightedChains.DThree.Eventual.LocalRigidity

/-! Every seven-vertex test is contained in a two-coordinate square. -/

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

abbrev Cell := Digit × Digit
def grid {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1)) (z : Word m) : Cell ↪ Word (m+2) where
  toFun u := square i j z u.1 u.2
  inj' := by
    intro u v h
    exact Prod.ext (by simpa using congrFun h i) (by simpa using congrFun h (i.succAbove j))

@[simp] theorem grid_apply {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1)) (z : Word m) (u : Cell) :
    grid i j z u = square i j z u.1 u.2 := rfl

theorem grid_le {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1)) (z : Word m) (u v : Cell) :
    grid i j z u ≤ grid i j z v ↔ u ≤ v := by
  constructor
  · intro h
    exact ⟨by simpa using h i,by simpa using h (i.succAbove j)⟩
  · intro h d
    refine Fin.succAboveCases i ?_ (fun l ↦ ?_) d
    · simpa [grid,square] using h.1
    · refine Fin.succAboveCases j ?_ (fun l ↦ ?_) l
      · simpa [grid,square] using h.2
      · simp [grid,square]

theorem grid_distance {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1)) (z : Word m) (u v : Cell) :
    hammingDistance (grid i j z u) (grid i j z v) ≤ 2 := by
  let q := i.succAbove j
  have hs : differingCoordinates (grid i j z u) (grid i j z v) ⊆ {i,q} := by
    intro d hd
    by_contra hn
    have hi : d ≠ i := fun h ↦ hn (mem_insert.mpr (Or.inl h))
    obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hi
    have hj : r ≠ j := fun he ↦ hn (he ▸ mem_insert_of_mem (mem_singleton_self q))
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact (mem_filter.mp hd).2 (by simp [grid,square])
  exact (card_le_card hs).trans (card_le_two ..)

def SquareTest (S : Finset Cell) : Prop :=
  S.card = 7 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≤ v ∨ v ≤ u

theorem grid_test {m : ℕ} (i : Fin (m+2)) (j : Fin (m+1)) (z : Word m)
    {S : Finset Cell} (hs : SquareTest S) : Test 2 (S.map (grid i j z)) := by
  refine ⟨by simpa using hs.1,?_⟩
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  exact ⟨(hs.2 _ hu _ hv).imp (fun h ↦ (grid_le ..).2 h) (fun h ↦ (grid_le ..).2 h),
    grid_distance ..⟩

theorem test_in_square {m : ℕ} {T : Finset (Word (m+2))} (hT : Test 2 T) :
    ∃ i j z S, SquareTest S ∧ T = S.map (grid i j z) := by
  classical
  have hn : T.Nonempty := card_pos.mp (by rw [hT.1]; omega)
  obtain ⟨lo,hl,hlo⟩ := exists_min_image T rank hn
  obtain ⟨hi,hh,hhi⟩ := exists_max_image T rank hn
  have bounds (x) (hx : x ∈ T) : lo ≤ x ∧ x ≤ hi := by
    constructor
    · rcases (hT.2 _ hl _ hx).1 with h|h
      · exact h
      · by_contra ne
        exact (rank_strictMono h (fun e ↦ ne e.ge)).not_ge (hlo _ hx)
    · rcases (hT.2 _ hx _ hh).1 with h|h
      · exact h
      · by_contra ne
        exact (rank_strictMono h (fun e ↦ ne e.ge)).not_ge (hhi _ hx)
  have hd := (hT.2 _ hl _ hh).2
  obtain ⟨I,hI,_,hcard⟩ := exists_subsuperset_card_eq (subset_univ (differingCoordinates lo hi))
    hd (by simp : 2 ≤ (univ : Finset (Fin (m+2))).card)
  obtain ⟨i,p,hip,rfl⟩ := card_eq_two.mp hcard
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hip.symm
  let z : Word m := fun l ↦ lo (i.succAbove (j.succAbove l))
  let e := grid i j z
  let pr (x : Word (m+2)) : Cell := (x i,x (i.succAbove j))
  have inv (x) (hx : x ∈ T) : e (pr x) = x := by
    funext d
    refine Fin.succAboveCases i (by simp [e,pr]) (fun r ↦ ?_) d
    refine Fin.succAboveCases j (by simp [e,pr]) (fun l ↦ ?_) r
    let v := i.succAbove (j.succAbove l)
    have hv : v ∉ ({i,i.succAbove j} : Finset _) := by simp [v,Fin.succAbove_ne]
    have he : lo v = hi v := by
      by_contra ne
      exact hv (hI (mem_filter.mpr ⟨mem_univ _,ne⟩))
    have hr := le_antisymm ((bounds _ hx).1 v) (((bounds _ hx).2 v).trans he.ge)
    simpa [e,grid,square,pr,z,v] using hr
  let S := T.image pr
  have eqT : T = S.map e := by
    ext x
    constructor
    · intro hx
      exact mem_map.mpr ⟨pr x,mem_image_of_mem _ hx,inv x hx⟩
    · intro hx
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      rwa [inv y hy]
  refine ⟨i,j,z,S,⟨by have hc := hT.1; rwa [eqT,card_map] at hc,?_⟩,eqT⟩
  intro u hu v hv
  have ha : e u ∈ T := eqT ▸ mem_map_of_mem _ hu
  have hb : e v ∈ T := eqT ▸ mem_map_of_mem _ hv
  exact (hT.2 _ ha _ hb).1.imp (fun h ↦ (grid_le ..).1 h) (fun h ↦ (grid_le ..).1 h)

end WeightedChains.DThree.PathPolynomial
