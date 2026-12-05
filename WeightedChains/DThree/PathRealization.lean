import WeightedChains.DThree.PathHistogram
import WeightedChains.DThree.PathSwitching

/-! Realize the path multiplicities by a partition of the original labelled
coordinates. Each slot is matched to a coordinate with the same ordered
pair of digits. -/

namespace WeightedChains.DThree.PathRealization

open WeightedChains.Cube Diagonal PathSwitching PathCounts PathCounts.Kind Finset

private def shape : Kind → Path
  | e01 => .edge 0 1 (by omega)
  | e02 => .edge 0 2 (by omega)
  | e03 => .edge 0 3 (by omega)
  | e12 => .edge 1 2 (by omega)
  | e13 => .edge 1 3 (by omega)
  | e23 => .edge 2 3 (by omega)
  | p012 => .viaOne 2 (by omega)
  | p013 => .viaOne 3 (by omega)
  | p023 => .viaTwo 0 (by omega)
  | p123 => .viaTwo 1 (by omega)
  | p0123 => .full

private def occurrences (k : Kind) (ab : Fin 4 × Fin 4) : ℕ :=
  ∑ j, if ((shape k).lower j, (shape k).upper j) = ab then 1 else 0

variable {n : ℕ}

private def indicator (a b : Fin 4) (ab : Fin 4 × Fin 4) : ℕ :=
  if (a,b) = ab then 1 else 0

private def weight (ab : Fin 4 × Fin 4) : Path → ℕ
  | .edge a b _ => indicator a b ab
  | .viaOne b _ => indicator 0 1 ab + indicator 1 b ab
  | .viaTwo a _ => indicator a 2 ab + indicator 2 3 ab
  | .full => indicator 0 1 ab + indicator 1 2 ab + indicator 2 3 ab

private theorem occurrences_eq (k : Kind) (ab : Fin 4 × Fin 4) :
    occurrences k ab = weight ab (shape k) := by
  unfold occurrences
  generalize shape k = p
  cases p <;> simp only [Path.length, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three] <;> rfl

private theorem weighted_occurrences (v : Edges) (ab : Fin 4 × Fin 4) :
    ∑ k, count v k * occurrences k ab =
      v.a * indicator 0 1 ab + v.b * indicator 0 2 ab + v.c * indicator 0 3 ab +
      v.d * indicator 1 2 ab + v.e * indicator 1 3 ab + v.f * indicator 2 3 ab := by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := edge_counts v
  have kinds : (univ : Finset Kind) =
      {e01,e02,e03,e12,e13,e23,p012,p013,p023,p123,p0123} := by
    ext k
    cases k <;> simp
  rw [kinds, ← h01, ← h02, ← h03, ← h12, ← h13, ← h23]
  simp [occurrences_eq, shape, weight]
  ring

private theorem changing_slots (x y : Word n) (a b : Fin 4) :
    ∑ k, count (edges x y) k * occurrences k (a,b) =
      if a < b then joint x y a b else 0 := by
  rw [weighted_occurrences]
  fin_cases a <;> fin_cases b <;> norm_num [indicator, edges, Fin.ext_iff, Fin.lt_def] <;> rfl

private abbrev Slots (x y : Word n) :=
  Fixed x y ⊕ (Σ p : Paths x y, Fin (shape p.1).length)

private def label {x y : Word n} : Slots x y → Fin 4 × Fin 4
  | .inl c => (c.1, c.1)
  | .inr ⟨p,j⟩ => ((shape p.1).lower j, (shape p.1).upper j)

private theorem slot_card {x y : Word n} (le : x ≤ y) (a b : Fin 4) :
    Fintype.card {s : Slots x y // label s = (a,b)} = joint x y a b := by
  have fixed : (∑ c : Fixed x y, if (c.1,c.1) = (a,b) then 1 else 0) =
      if a = b then joint x y a a else 0 := by
    rw [Fintype.sum_sigma]
    rw [sum_eq_single a]
    · by_cases h : a = b <;> simp [h]
    · intro d _ hd
      simp [hd]
    · simp
  have moving : (∑ q : Σ p : Paths x y, Fin (shape p.1).length,
      if ((shape q.1.1).lower q.2, (shape q.1.1).upper q.2) = (a,b) then 1 else 0) =
      ∑ k, count (edges x y) k * occurrences k (a,b) := by
    rw [Fintype.sum_sigma]
    change (∑ p : Paths x y, occurrences p.1 (a,b)) = _
    rw [Fintype.sum_sigma]
    simp
  rw [Fintype.card_subtype, card_filter, Fintype.sum_sum_type]
  rw [show (∑ c : Fixed x y, if label (.inl c : Slots x y) = (a,b) then 1 else 0) =
    _ from fixed]
  rw [show (∑ q, if label (.inr q : Slots x y) = (a,b) then 1 else 0) = _ from moving]
  rw [changing_slots]
  rcases lt_trichotomy a b with lt | rfl | gt
  · simp [lt, lt.ne]
  · simp
  · simp [gt.ne', not_lt.mpr gt.le, joint_of_gt le gt]

/-- Every comparable pair admits the arrangement with the path count given by
`card_paths`. Matching the joint digit classes preserves both endpoint labels
of every original coordinate. -/
noncomputable def arrangement {x y : Word n} (le : x ≤ y) :
    Arrangement x y (Paths x y) (Fixed x y) := by
  let fiber (ab : Fin 4 × Fin 4) :
      {s : Slots x y // label s = ab} ≃ {i : Fin n // (x i,y i) = ab} :=
    Fintype.equivOfCardEq (by
      obtain ⟨a,b⟩ := ab
      rw [slot_card le]
      simp [joint, Fintype.card_subtype])
  let slot := Equiv.ofFiberEquiv fiber
  have matched (s : Slots x y) : (x (slot s), y (slot s)) = label s :=
    Equiv.ofFiberEquiv_map fiber s
  refine ⟨fun p ↦ shape p.1, slot, ?_, ?_, ?_⟩
  · intro c
    exact (congrArg Prod.fst (matched (.inl c))).trans (congrArg Prod.snd (matched (.inl c))).symm
  · intro p j
    exact congrArg Prod.fst (matched (.inr ⟨p,j⟩))
  · intro p j
    exact congrArg Prod.snd (matched (.inr ⟨p,j⟩))

end WeightedChains.DThree.PathRealization
