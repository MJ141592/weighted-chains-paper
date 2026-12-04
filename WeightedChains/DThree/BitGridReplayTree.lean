import WeightedChains.DThree.BitGridReplayWitness
import WeightedChains.DThree.SquareTenRows

/-! A spanning tree for the two central rank residues. The encoded distances
strictly decrease from each non-root vertex to its declared predecessor. -/
namespace WeightedChains.DThree.BitGridReplay

open SquareTenRows (allIndices allIndices_iff)

private def previous (d h u : ℕ) : ℕ × ℕ :=
  if colour h u = 11 then target d h u
  else if d = 0 then (h,u-1) else if d = 1 then (h-1,u+1) else (h+11,u+11)

private def depth (h u : ℕ) := treeCode h u / 4

private def predecessorOK (h u : ℕ) : Prop :=
  let d := treeCode h u % 4
  let q := previous d h u
  q.1 ≤ 121 ∧ q.2 ≤ 121 ∧ central q.1 q.2 ∧ depth q.1 q.2 < depth h u ∧
    (if colour h u = 11 then validEdge d h u
     else validEdge d q.1 q.2 ∧ target d q.1 q.2 = (h,u))

private instance (h u : ℕ) : Decidable (predecessorOK h u) := by
  unfold predecessorOK
  dsimp only
  infer_instance

private def treeRow (h : ℕ) : Bool :=
  allIndices (fun u ↦
    if central h u → (h,u) = (0,11) ∨ predecessorOK h u then true else false) 122

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem treeRows : allIndices treeRow 122 = true := by rfl

/-- To propagate a property over both central residues it suffices to propagate it
across the three sorts of edges, starting at the vertex (0,11). -/
theorem central_induction (P : ℕ × ℕ → Prop) (start : P (0,11))
    (along : ∀ d h u, validEdge d h u → (P (h,u) ↔ P (target d h u)))
    (h u : ℕ) (hh : h ≤ 121) (hu : u ≤ 121) (hc : central h u) : P (h,u) := by
  have visit (n : ℕ) : ∀ h u, depth h u = n → h ≤ 121 → u ≤ 121 → central h u → P (h,u) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h u hd hh hu hc
      have hr := (allIndices_iff ..).mp treeRows h (by omega)
      have hv := (allIndices_iff ..).mp hr u (by omega)
      have valid : central h u → (h,u) = (0,11) ∨ predecessorOK h u := by
        by_contra bad
        simp only [if_neg bad, Bool.false_eq_true] at hv
      rcases valid hc with root | link
      · rwa [root]
      · let d := treeCode h u % 4
        let q := previous d h u
        obtain ⟨qh, qu, qc, smaller, adj⟩ := link
        have prior : P q := ih (depth q.1 q.2) (hd ▸ smaller) q.1 q.2 rfl qh qu qc
        by_cases low : colour h u = 11
        · rw [if_pos low] at adj
          apply (along d h u adj).mpr
          simpa only [q, previous, low, if_true] using prior
        · rw [if_neg low] at adj
          have next := (along d q.1 q.2 adj.1).mp prior
          exact (show target d q.1 q.2 = (h,u) from adj.2) ▸ next
  exact visit _ h u rfl hh hu hc

end WeightedChains.DThree.BitGridReplay
