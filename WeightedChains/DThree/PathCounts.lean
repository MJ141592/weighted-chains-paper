import Mathlib.Tactic

/-! Integer multiplicities for a decomposition of the six increasing edge
types on four ordered digits into paths. -/

namespace WeightedChains.DThree.PathCounts

/-- The first six entries are single edges, followed by the four two-edge
paths and the three-edge path in lexicographic order. -/
inductive Kind
  | e01 | e02 | e03 | e12 | e13 | e23 | p012 | p013 | p023 | p123 | p0123
  deriving DecidableEq

open Kind

instance : Fintype Kind where
  elems := {e01, e02, e03, e12, e13, e23, p012, p013, p023, p123, p0123}
  complete p := by cases p <;> simp

/-- A histogram of the six strictly increasing ordered pairs. -/
structure Edges where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

/-- Pair the slots at digit one, then continue as many paths as possible at two. -/
def count (v : Edges) : Kind → ℕ :=
  let g := min v.a v.d
  let h := min (v.a-g) v.e
  let i := min g v.f
  let j := min (v.d-g) (v.f-i)
  let l := min v.b (v.f-i-j)
  fun
  | .e01 => v.a-g-h
  | .e02 => v.b-l
  | .e03 => v.c
  | .e12 => v.d-g-j
  | .e13 => v.e-h
  | .e23 => v.f-i-j-l
  | .p012 => g-i
  | .p013 => h
  | .p023 => l
  | .p123 => j
  | .p0123 => i

/-- The constructed paths use every edge with its prescribed multiplicity. -/
theorem edge_counts (v : Edges) :
    let p := count v
    p e01 + p p012 + p p013 + p p0123 = v.a ∧
    p e02 + p p023 = v.b ∧ p e03 = v.c ∧
    p e12 + p p012 + p p123 + p p0123 = v.d ∧
    p e13 + p p013 = v.e ∧
    p e23 + p p023 + p p123 + p p0123 = v.f := by
  dsimp [count]
  omega

/-- The number of paths equals the sum of the positive net outflows. -/
theorem total (v : Edges) :
    ∑ p, count v p = v.a+v.b+v.c + (v.d+v.e-v.a) + (v.f-(v.b+v.d)) := by
  have all : (Finset.univ : Finset Kind) =
      {e01,e02,e03,e12,e13,e23,p012,p013,p023,p123,p0123} := by
    ext p
    cases p <;> simp
  rw [all]
  simp [count]
  omega

end WeightedChains.DThree.PathCounts
