import WeightedChains.DThree.SquareElevenEdges
import WeightedChains.DThree.SquareElevenRow
import WeightedChains.DThree.SquareElevenTables
import WeightedChains.DThree.SquareTenRows

/-! Replay the positive two-type rows covering all labelled central edges. -/

namespace WeightedChains.DThree.SquareElevenEdgeReplay

open WeightedChains.Cube Eventual FibreTypes SquareEleven SquareElevenRow
open SquareElevenTables (numberOfRows zCode slots weight)
open SquareTenRows (allIndices allIndices_iff)
open Finset

/-- The first three moves raise one digit. The fourth lowers eleven threes to zeros. -/
def moved (t : Counts) : ℕ → Counts
  | 0 => quad (t 0 - 1) (t 1 + 1) (t 2) (t 3)
  | 1 => quad (t 0) (t 1 - 1) (t 2 + 1) (t 3)
  | 2 => quad (t 0) (t 1) (t 2 - 1) (t 3 + 1)
  | _ => quad (t 0 + 11) (t 1) (t 2) (t 3 - 11)

def feasible (t : Counts) : ℕ → Bool
  | 0 => Nat.blt 0 (t 0)
  | 1 => Nat.blt 0 (t 1)
  | 2 => Nat.blt 0 (t 2)
  | _ => Nat.ble 11 (t 3)

private def hasType (v : ℕ) (t : Counts) : Bool :=
  contains (zCode v) (slots v) (t 0) (t 1) (t 2) (t 3)

private def checkEntry (record : ℕ → ℕ) (id : ℕ) (t u : Counts) : Bool :=
  let i := id - 1
  let v := record i
  Nat.blt 0 id && Nat.blt i numberOfRows && Nat.blt 0 (weight v) &&
    sizeLE2 (slots v) && hasType v t && hasType v u

private def checkType (record : ℕ → ℕ) (edgeEntry : ℕ → ℕ → ℕ → ℕ → ℕ)
    (a b c : ℕ) : Bool :=
  let d := 121 - a - b - c
  if (b + 2*c + 3*d) % 34 = 11 then
    let t := quad a b c d
    allIndices (fun l ↦ if feasible t l then
      checkEntry record (edgeEntry a b c l) t (moved t l) else true) 4
  else true

/-- Check each feasible move from every phase-eleven type with `a` zeros. -/
def checked (record : ℕ → ℕ) (edgeEntry : ℕ → ℕ → ℕ → ℕ → ℕ) (a : ℕ) : Bool :=
  allIndices (fun b ↦ allIndices (fun c ↦ checkType record edgeEntry a b c)
    (121 - a - b + 1)) (121 - a + 1)

private theorem split_counts {n : ℕ} (x : Word n) (I : Finset (Fin n)) (s : Digit)
    (inside : ∀ i ∈ I, x i = s) (d : Digit) :
    typeOf x d = onSet x Iᶜ d + if s = d then I.card else 0 := by
  unfold typeOf onSet
  rw [card_filter, card_filter, ← sum_add_sum_compl I (fun i ↦ if x i = d then 1 else 0)]
  have h := sum_congr (s₁ := I) (g := fun _ ↦ if s = d then 1 else 0) rfl
    (fun i hi ↦ congrArg (fun v : Digit ↦ if v = d then 1 else 0) (inside i hi))
  rw [h, Nat.add_comm]
  by_cases hs : s = d <;> simp [hs]

private theorem change_counts {n : ℕ} {x y : Word n} {I : Finset (Fin n)} {s t : Digit}
    (inside : ∀ i ∈ I, x i = s ∧ y i = t) (outside : ∀ i ∉ I, y i = x i) :
    ∃ z : Counts, (∀ d, typeOf x d = z d + if s = d then I.card else 0) ∧
      (∀ d, typeOf y d = z d + if t = d then I.card else 0) := by
  refine ⟨onSet x Iᶜ, split_counts x I s (fun i hi ↦ (inside i hi).1), ?_⟩
  intro d
  rw [split_counts y I t (fun i hi ↦ (inside i hi).2)]
  congr 1
  exact congrArg card (filter_congr (fun i hi ↦ by rw [outside i (mem_compl.mp hi)]))

private theorem one_digit_move {s t : Digit} (step : t.val = s.val + 1)
    {A B z : Counts}
    (hx : ∀ d, A d = z d + if s = d then 1 else 0)
    (hy : ∀ d, B d = z d + if t = d then 1 else 0) :
    ∃ l < 4, feasible A l = true ∧ B = moved A l := by
  refine ⟨s.val, s.isLt, ?_⟩
  fin_cases s <;> fin_cases t <;> norm_num at step
  all_goals
    constructor
    · simp [feasible, hx]
    · funext d
      fin_cases d <;> simp [moved, quad, hx, hy]

/-- Every labelled central edge has one of the four tabulated type moves. -/
theorem type_move {x y : Word 121} (h : CentralEdge x y) :
    ∃ l < 4, feasible (typeOf x) l = true ∧ typeOf y = moved (typeOf x) l := by
  obtain ⟨_, ⟨hle, hr⟩ | down⟩ := h
  · have upper := distance_le_rank_sub hle
    have lower := rank_sub_le_hammingDistance_mul x y hle
    have card1 : (differingCoordinates x y).card = 1 := by
      change hammingDistance x y = 1
      omega
    obtain ⟨i, hi⟩ := card_eq_one.mp card1
    have outside (j) (hj : j ∉ ({i} : Finset _)) : y j = x j := by
      by_contra hn
      exact hj (hi ▸ mem_filter.mpr ⟨mem_univ j, Ne.symm hn⟩)
    have rest : ∑ j ∈ univ.erase i, (y j).val = ∑ j ∈ univ.erase i, (x j).val :=
      sum_congr rfl (fun j hj ↦ congrArg Fin.val (outside j (fun h ↦
        (mem_erase.mp hj).1 (mem_singleton.mp h))))
    have step : (y i).val = (x i).val + 1 := by
      unfold rank at hr
      rw [← sum_erase_add _ (fun j ↦ (y j).val) (mem_univ i),
        ← sum_erase_add _ (fun j ↦ (x j).val) (mem_univ i), rest] at hr
      omega
    obtain ⟨z, hx, hy⟩ := change_counts (x := x) (y := y) (I := {i}) (s := x i) (t := y i)
      (fun j hj ↦ (mem_singleton.mp hj) ▸ ⟨rfl, rfl⟩) outside
    apply one_digit_move (z := z) step
    · simpa only [card_singleton] using hx
    · simpa only [card_singleton] using hy
  · obtain ⟨I, size, inside, outside⟩ := (downward_iff x y).mp down
    obtain ⟨z, hx, hy⟩ := change_counts inside outside
    refine ⟨3, by norm_num, ?_, ?_⟩
    · simp [feasible, hx, size]
    · funext d
      fin_cases d <;> simp [moved, quad, hx, hy, size]

/-- Each actual central edge has a positive row containing exactly its two endpoint types. -/
theorem exists_row {record : ℕ → ℕ} {edgeEntry : ℕ → ℕ → ℕ → ℕ → ℕ}
    (validRows : ∀ i < numberOfRows, valid (zCode (record i)) (slots (record i)) = true)
    (checks : ∀ a < 122, checked record edgeEntry a = true)
    {x y : Word 121} (edge : CentralEdge x y) :
    ∃ i < numberOfRows, 0 < weight (record i) ∧
      row (zCode (record i)) (slots (record i)) = {typeOf x, typeOf y} := by
  let t := typeOf x
  have mass : t 0 + t 1 + t 2 + t 3 = 121 := by
    have total : ∑ j : Digit, t j = 121 := sum_typeOf x
    rwa [Fin.sum_univ_four] at total
  have d : 121 - t 0 - t 1 - t 2 = t 3 := by omega
  have digits : quad (t 0) (t 1) (t 2) (t 3) = t := by
    funext j
    fin_cases j <;> rfl
  have r : t 1 + 2 * t 2 + 3 * t 3 = rank x := by
    simpa [typeRank, Fin.sum_univ_four, t] using rank_type x
  have phase11 : rank x % 34 = 11 := by
    have ph := edge.1
    change ((rank x : ℕ) : ZMod 34) = ((11 : ℕ) : ZMod 34) at ph
    exact (ZMod.natCast_eq_natCast_iff ..).mp ph
  have checkedType : checkType record edgeEntry (t 0) (t 1) (t 2) = true :=
    (allIndices_iff ..).mp ((allIndices_iff ..).mp (checks (t 0) (by omega)) (t 1) (by omega))
      (t 2) (by omega)
  simp only [checkType, d, r, phase11, if_pos, digits] at checkedType
  obtain ⟨l, hl, canMove, movedTo⟩ := type_move edge
  have entryOK := (allIndices_iff ..).mp checkedType l hl
  change feasible t l = true at canMove
  change typeOf y = moved t l at movedTo
  rw [if_pos canMove, ← movedTo] at entryOK
  simp only [checkEntry, Bool.and_eq_true, Nat.blt_eq, and_assoc] at entryOK
  obtain ⟨_, hi, positive, small, leftHit, rightHit⟩ := entryOK
  have hv := validRows _ hi
  have hx := (contains_iff hv t).mp leftHit
  have hy := (contains_iff hv (typeOf y)).mp rightHit
  refine ⟨_, hi, positive, Eq.symm (eq_of_subset_of_card_le (s := {typeOf x, typeOf y}) ?_ ?_)⟩
  · exact insert_subset hx (singleton_subset_iff.mpr hy)
  · have distinct : typeOf x ≠ typeOf y := by
      intro eqn
      have hr : rank x = rank y := by rw [← rank_type x, ← rank_type y, eqn]
      rcases edge.2 with ⟨_, up⟩ | ⟨_, down, _⟩ <;> omega
    rw [card_pair_eq_two_iff.mpr distinct]
    exact card_le_two small

end WeightedChains.DThree.SquareElevenEdgeReplay
