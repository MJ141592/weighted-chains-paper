import WeightedChains.DThree.Diagonal.OrbitBalls

/-! A comparable pair of representatives gives an exchange bound for arbitrary
labelled subsets of their coordinate orbits. -/

namespace WeightedChains.DThree.OrbitExchange

open Finset WeightedChains.Cube WeightedChains.DThree.Diagonal
noncomputable section

private theorem rotate_mem {n : ℕ} (p : Perm n) (x : Word n) :
    rotate p x ∈ rotationOrbit x := mem_image.mpr ⟨p, mem_univ _, rfl⟩

private theorem rotate_comp {n : ℕ} (p q : Perm n) (x : Word n) :
    rotate q (rotate p x) = rotate (p*q) x := rfl

private theorem rotate_mem_iff {n : ℕ} (p : Perm n) (x y : Word n) :
    rotate p y ∈ rotationOrbit x ↔ y ∈ rotationOrbit x := by
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := mem_image.mp h
    refine mem_image.mpr ⟨q*p⁻¹, mem_univ _, ?_⟩
    rw [← rotate_comp, hq, rotate_comp, mul_inv_cancel]
    rfl
  · intro h
    obtain ⟨q, _, rfl⟩ := mem_image.mp h
    rw [rotate_comp]
    exact rotate_mem _ _

private theorem orbit_density {n : ℕ} (B : Finset (Word n)) (x : Word n) :
    (rotationOrbit x).card * orbitSum B x =
      Fintype.card (Perm n) * (B ∩ rotationOrbit x).card := by
  let V := rotationOrbit x
  have term (y : Word n) : orbitSum (B ∩ V) y = if y ∈ V then orbitSum B x else 0 := by
    by_cases hy : y ∈ V
    · rw [if_pos hy]
      obtain ⟨q, _, rfl⟩ := mem_image.mp hy
      calc
        orbitSum (B ∩ V) (rotate q x) = orbitSum B (rotate q x) := by
          apply sum_congr rfl
          intro p _
          have hr : rotate p (rotate q x) ∈ V := (rotate_mem_iff p x _).mpr (rotate_mem q x)
          simp [marks, hr]
        _ = orbitSum B x := Equiv.sum_comp (Equiv.mulLeft q) (fun p ↦ marks B p x)
    · rw [if_neg hy]
      apply sum_eq_zero
      intro p _
      have h : rotate p y ∉ V := fun hp ↦ hy ((rotate_mem_iff p x _).mp hp)
      simp [marks, h]
  calc
    (rotationOrbit x).card * orbitSum B x = ∑ y, orbitSum (B ∩ V) y := by
      simp_rw [term]
      simp [V]
    _ = _ := sum_orbit _

private theorem ratio_le_of_rotate {n : ℕ} {x y : Word n} {X Y : Finset (Word n)}
    (hx : X ⊆ rotationOrbit x) (hy : Y ⊆ rotationOrbit y)
    (htest : ∀ p : Perm n, rotate p x ∈ X → rotate p y ∈ Y) :
    X.card * (rotationOrbit y).card ≤ Y.card * (rotationOrbit x).card := by
  have hs : orbitSum X x ≤ orbitSum Y y := by
    apply sum_le_sum
    intro p _
    by_cases h : rotate p x ∈ X
    · simp [marks, h, htest p h]
    · simp [marks, h]
  have ha := orbit_density X x
  have hb := orbit_density Y y
  rw [inter_eq_left.mpr hx] at ha
  rw [inter_eq_left.mpr hy] at hb
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card (Perm n) from Fintype.card_pos)
  calc
    _ = (rotationOrbit y).card * ((rotationOrbit x).card * orbitSum X x) := by rw [ha]; ring
    _ ≤ (rotationOrbit y).card * ((rotationOrbit x).card * orbitSum Y y) := by gcongr
    _ = _ := by rw [mul_left_comm, hb]; ring

private theorem card_le_of_rotate {n : ℕ} {x y : Word n} {X Y : Finset (Word n)}
    (hsize : (rotationOrbit x).card ≤ (rotationOrbit y).card)
    (hx : X ⊆ rotationOrbit x) (hy : Y ⊆ rotationOrbit y)
    (htest : ∀ p : Perm n, rotate p x ∈ X → rotate p y ∈ Y) : X.card ≤ Y.card := by
  have he := (Nat.mul_le_mul_left X.card hsize).trans (ratio_le_of_rotate hx hy htest)
  exact Nat.le_of_mul_le_mul_right he (card_pos.mpr ⟨_,rotate_mem 1 x⟩)

/-- Simultaneously permuting the coordinates of a pair gives a matching of
the complete first orbit into the second whenever the second is at least as large. -/
theorem matching {n : ℕ} (x y : Word n)
    (hsize : (rotationOrbit x).card ≤ (rotationOrbit y).card) :
    ∃ f : (rotationOrbit x) → Word n, Function.Injective f ∧
      ∀ z, ∃ p : Perm n, rotate p x = z.val ∧ rotate p y = f z := by
  let neighbours (z : rotationOrbit x) : Finset (Word n) :=
    (univ.filter fun p : Perm n ↦ rotate p x = z.val).image fun p ↦ rotate p y
  obtain ⟨f,hf,edge⟩ : ∃ f : (rotationOrbit x) → Word n, Function.Injective f ∧
      ∀ z, f z ∈ neighbours z := by
    apply (all_card_le_biUnion_card_iff_existsInjective' neighbours).mp
    intro s
    let X := s.image Subtype.val
    let Y := s.biUnion neighbours
    have hx : X ⊆ rotationOrbit x := by
      intro _ hz
      obtain ⟨z,_,rfl⟩ := mem_image.mp hz
      exact z.property
    have hy : Y ⊆ rotationOrbit y := by
      intro _ hu
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp hu
      obtain ⟨p,_,rfl⟩ := mem_image.mp hz
      exact rotate_mem p y
    have he := card_le_of_rotate hsize hx hy (by
      intro p hp
      obtain ⟨z,hz,he⟩ := mem_image.mp hp
      exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,he.symm⟩,rfl⟩⟩)
    simpa only [X, Y, card_image_of_injective _ Subtype.val_injective] using he
  refine ⟨f,hf,?_⟩
  intro z
  obtain ⟨p,hp,h⟩ := mem_image.mp (edge z)
  exact ⟨p,(mem_filter.mp hp).2,h⟩

/-- The fraction selected in one orbit is at most the fraction missing in any
other orbit containing the other endpoint of a forbidden pair. -/
theorem selected_ratio_le_missing {n k : ℕ} {x y : Word n} {B : Finset (Word n)}
    (sep : KSeparated (↑B : Set (Word n)) k) (hne : x ≠ y)
    (hcomp : x ≤ y ∨ y ≤ x) (hdist : hammingDistance x y ≤ k) :
    (B ∩ rotationOrbit x).card * (rotationOrbit y).card ≤
      (rotationOrbit y \ B).card * (rotationOrbit x).card := by
  apply ratio_le_of_rotate inter_subset_right sdiff_subset
  intro p hx
  refine mem_sdiff.mpr ⟨rotate_mem p y,?_⟩
  intro hy
  have hxy : rotate p x ≠ rotate p y := fun h ↦ hne ((rotate p).injective h)
  rcases hcomp with le | le
  · have he := sep (mem_inter.mp hx).1 hy (fun i ↦ le (p i)) hxy
    rw [rotate_distance] at he
    omega
  · have he := sep hy (mem_inter.mp hx).1 (fun i ↦ le (p i)) hxy.symm
    rw [rotate_distance, hammingDistance_comm y x] at he
    omega

/-- Any selected words in one type orbit force at least as many omissions
from a compatible, larger type orbit. -/
theorem selected_le_missing {n k : ℕ} {x y : Word n} {B : Finset (Word n)}
    (sep : KSeparated (↑B : Set (Word n)) k) (hne : x ≠ y)
    (hcomp : x ≤ y ∨ y ≤ x) (hdist : hammingDistance x y ≤ k)
    (hsize : (rotationOrbit x).card ≤ (rotationOrbit y).card) :
    (B ∩ rotationOrbit x).card ≤ (rotationOrbit y \ B).card := by
  have he := (Nat.mul_le_mul_left (B ∩ rotationOrbit x).card hsize).trans
    (selected_ratio_le_missing sep hne hcomp hdist)
  exact Nat.le_of_mul_le_mul_right he (card_pos.mpr ⟨_,rotate_mem 1 x⟩)

/-- Positive one-digit changes inside a column of distinct digits, together with zero. -/
def up (S : Finset (Fin 4)) : Finset ℕ :=
  insert 0 ((S ×ˢ Sᶜ).image fun p ↦ (p.2 : ℕ) - p.1)

/-- Negative one-digit changes expressed as positive magnitudes, together with zero. -/
def down (S : Finset (Fin 4)) : Finset ℕ :=
  insert 0 ((S ×ˢ Sᶜ).image fun p ↦ (p.1 : ℕ) - p.2)

private def allColumns (p : Finset (Fin 4) → Bool) : Bool :=
  (univ.filter (fun S ↦ p S = false)).card == 0

private theorem columnCheck {p : Finset (Fin 4) → Bool} (h : allColumns p = true)
    (S : Finset (Fin 4)) : p S = true := by
  have empty := card_eq_zero.mp (beq_iff_eq.mp h : (univ.filter (fun T ↦ p T = false)).card = 0)
  cases val : p S with
  | true => rfl
  | false =>
    have mem : S ∈ univ.filter (fun T ↦ p T = false) := mem_filter.mpr ⟨mem_univ _,val⟩
    simp [empty] at mem

private def centerTable : Bool :=
  allColumns fun S ↦
    ((Icc 0 ((3*S.card+1-2*∑ a ∈ S, (a:ℕ))/2) \ up S).card == 0) &&
    ((Icc 0 ((2*(∑ a ∈ S, (a:ℕ))+1-3*S.card)/2) \ down S).card == 0)

private def intervalTable : Bool :=
  allColumns fun S ↦
    if S.Nonempty ∧ S ≠ univ ∧ S ≠ {0,2} ∧ S ≠ {1,3} then
      (Icc 0 ((up S).sup id) == up S) && (Icc 0 ((down S).sup id) == down S) &&
        Nat.ble 3 ((up S).sup id + (down S).sup id)
    else true

/-- Every column can cover the one-sided interval up to either rounding of its
own half-rank correction. -/
theorem column_center : ∀ S : Finset (Fin 4),
    Icc 0 ((3*S.card+1-2*∑ a ∈ S, (a:ℕ))/2) ⊆ up S ∧
    Icc 0 ((2*(∑ a ∈ S, (a:ℕ))+1-3*S.card)/2) ⊆ down S := by
  intro S
  have ok : centerTable = true := by rfl
  have h := columnCheck ok S
  simp only [Bool.and_eq_true,beq_iff_eq,card_eq_zero,sdiff_eq_empty_iff_subset] at h
  exact h

/-- Apart from the even and odd pairs, each nontrivial column supplies complete
upward and downward intervals of combined width at least three. -/
theorem column_intervals : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ univ →
    S ≠ {0, 2} → S ≠ {1, 3} →
    Icc 0 ((up S).sup id) = up S ∧ Icc 0 ((down S).sup id) = down S ∧
    3 ≤ (up S).sup id + (down S).sup id := by
  intro S h₁ h₂ h₃ h₄
  have ok : intervalTable = true := by rfl
  have h := columnCheck ok S
  rw [if_pos ⟨h₁,h₂,h₃,h₄⟩] at h
  simp only [Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem exceptional_columns :
    up {0,2} = {0,1,3} ∧ down {0,2} = {0,1} ∧
    up {1,3} = {0,1} ∧ down {1,3} = {0,1,3} := by
  exact ⟨beq_iff_eq.mp rfl,beq_iff_eq.mp rfl,beq_iff_eq.mp rfl,beq_iff_eq.mp rfl⟩

/-- The only missing upward magnitude from p exceptional columns is 3p−1. -/
theorem exceptional_sums (p j : ℕ) :
    (∃ a b : ℕ, a+b ≤ p ∧ 3*a+b = j) ↔ j ≤ 3*p ∧ j+1 ≠ 3*p := by
  constructor
  · rintro ⟨a,b,hab,rfl⟩
    omega
  · rintro ⟨hj,h⟩
    exact ⟨j/3,j%3,by omega,by omega⟩

end
end WeightedChains.DThree.OrbitExchange
