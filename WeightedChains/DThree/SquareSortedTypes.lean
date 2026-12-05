import WeightedChains.DThree.SquareOrbitCover

/-! Simultaneous labelled representatives for chains of four-digit types
on a common coordinate face. -/

namespace WeightedChains.DThree.SquareSortedTypes

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.FibreTypes Finset

/-- The numbers of digits at least one, two and three are ordered componentwise. -/
def TailLE (u v : Counts) : Prop :=
  u 1 + u 2 + u 3 ≤ v 1 + v 2 + v 3 ∧ u 2 + u 3 ≤ v 2 + v 3 ∧ u 3 ≤ v 3

theorem TailLE.refl (u : Counts) : TailLE u u := ⟨le_rfl, le_rfl, le_rfl⟩

theorem TailLE.trans {u v w : Counts} (h : TailLE u v) (g : TailLE v w) : TailLE u w :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩

/-- Arrange the digits in descending order. Each cumulative tail occupies
an initial segment of the coordinates. -/
def sortedWord (k : ℕ) (u : Counts) : Word k := fun i ↦
  if i.val < u 3 then 3 else if i.val < u 2 + u 3 then 2
  else if i.val < u 1 + u 2 + u 3 then 1 else 0

private theorem card_block {k a b : ℕ} (bound : a + b ≤ k) :
    ((univ : Finset (Fin k)).filter (fun i ↦ a ≤ i.val ∧ i.val < a + b)).card = b := by
  have eqn : ((univ : Finset (Fin k)).filter (fun i ↦ a ≤ i.val ∧ i.val < a + b)).map
      Fin.valEmbedding = Ico a (a + b) := by
    ext j
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_map.mp h
      exact mem_Ico.mpr (mem_filter.mp hi).2
    · intro h
      obtain ⟨hl, hr⟩ := mem_Ico.mp h
      exact mem_map.mpr ⟨⟨j, hr.trans_le bound⟩, mem_filter.mpr ⟨mem_univ _, hl, hr⟩, rfl⟩
  simpa using congrArg card eqn

theorem type_sortedWord {k : ℕ} {u : Counts} (mass : ∑ d, u d = k) :
    typeOf (sortedWord k u) = u := by
  have total : u 0 + u 1 + u 2 + u 3 = k := by simpa only [Fin.sum_univ_four] using mass
  let start : Digit → ℕ := ![u 1 + u 2 + u 3, u 2 + u 3, u 3, 0]
  have bound (d : Digit) : start d + u d ≤ k := by
    fin_cases d <;> simp [start] <;> omega
  funext d
  have block (i : Fin k) : sortedWord k u i = d ↔ start d ≤ i.val ∧ i.val < start d + u d := by
    have hi := i.isLt
    fin_cases d <;> dsimp [sortedWord, start] <;> split_ifs <;> norm_num <;> omega
  unfold typeOf
  rw [filter_congr (fun i _ ↦ block i)]
  exact card_block (bound d)

theorem sortedWord_le {k : ℕ} {u v : Counts} (h : TailLE u v) :
    sortedWord k u ≤ sortedWord k v := by
  obtain ⟨one, two, three⟩ := h
  intro i
  dsimp [sortedWord]
  split_ifs <;> norm_num [Fin.le_def] <;> omega

private theorem type_append {a b : ℕ} (x : Word a) (y : Word b) :
    typeOf (Fin.append x y) = typeOf x + typeOf y := by
  funext d
  simp only [typeOf, card_filter, Pi.add_apply, Fin.sum_univ_add]
  simp

/-- A chain of active digit types on a face of dimension `k` can be realized
simultaneously with any fixed exterior type. -/
theorem realizable_translate {n k : ℕ} (hkn : k ≤ n) (z : Counts) (A : Finset Counts)
    (hz : ∑ d, z d = n - k) (ha : ∀ u ∈ A, ∑ d, u d = k)
    (chain : ∀ u ∈ A, ∀ v ∈ A, TailLE u v ∨ TailLE v u) :
    SquareOrbitCover.Realizable n k (A.image (fun u ↦ z + u)) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  rw [Nat.add_sub_cancel] at hz
  let F := standard m k
  let label (u : Counts) := F.equiv (sortedWord m z, sortedWord k u)
  refine ⟨A.image label, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have lift {p q : Counts} (h : TailLE p q) : label p ≤ label q :=
      (F.le_iff ..).mpr ⟨le_rfl, sortedWord_le h⟩
    refine ⟨(chain u hu v hv).imp lift lift, ?_⟩
    dsimp only [label]
    rw [F.dist_eq, Eventual.dist_self, zero_add]
    exact SectionPhases.dist_le _ _
  · rw [image_image]
    apply image_congr
    intro u hu
    change typeOf (Fin.append (sortedWord m z) (sortedWord k u)) = z + u
    rw [type_append, type_sortedWord hz, type_sortedWord (ha u hu)]

end WeightedChains.DThree.SquareSortedTypes
