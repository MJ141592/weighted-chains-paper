import Mathlib

/-! Integer box and edge prices for the two-bit-count grid at the eleventh square. -/
namespace WeightedChains.DThree.BitGridReplay

open Finset

/-- Common denominator of the 34 reciprocal rank widths in an eleven-cube. -/
def common : ℕ := 949799555836367110006292622840678300

def width (r : ℕ) : ℕ :=
  [1, 11, 66, 286, 990, 2882, 7282, 16302, 32802, 59950, 100298, 154518, 220198,
    291258, 358490, 411334, 440484, 440484, 411334, 358490, 291258, 220198, 154518,
    100298, 59950, 32802, 16302, 7282, 2882, 990, 286, 66, 11, 1][r]?.getD 0

def scale : ℕ := 2000000000 * common

def localPrice (i j : ℕ) : ℕ := Nat.choose 11 i * Nat.choose 11 j * (common / width (2*i+j))

def colour (h u : ℕ) : ℕ := (2*h+u)%34

def central (h u : ℕ) : Prop := colour h u = 11 ∨ colour h u = 12

instance (h u : ℕ) : Decidable (central h u) := inferInstanceAs (Decidable (_ ∨ _))

/-- Contribution from all translates of the local box containing this grid point. -/
def boxPrice (box : ℕ → ℕ → ℕ) (h u : ℕ) : ℕ :=
  ∑ i ∈ range 12, ∑ j ∈ range 12,
    if i ≤ h ∧ j ≤ u then box (h-i) (u-j) * localPrice i j else 0

/-- The three directions go from residue 11 to residue 12. -/
def target (d h u : ℕ) : ℕ × ℕ :=
  if d = 0 then (h, u+1) else if d = 1 then (h+1, u-1) else (h-11, u-11)

def validEdge (d h u : ℕ) : Prop :=
  h ≤ 121 ∧ u ≤ 121 ∧ colour h u = 11 ∧
    ((d = 0 ∧ u < 121) ∨ (d = 1 ∧ h < 121 ∧ 0 < u) ∨ (d = 2 ∧ 11 ≤ h ∧ 11 ≤ u))

instance (d h u : ℕ) : Decidable (validEdge d h u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Three outgoing and three incoming edge contributions. The guards prevent
a spurious edge at a boundary where natural subtraction would truncate. -/
def incident (edge : ℕ → ℕ → ℕ → ℕ) (h u : ℕ) : ℕ :=
  edge 0 h u + edge 1 h u + edge 2 h u +
    (if 0 < u then edge 0 h (u-1) else 0) +
    (if 0 < h then edge 1 (h-1) (u+1) else 0) + edge 2 (h+11) (u+11)

def Scored (box : ℕ → ℕ → ℕ) (edge : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ h ≤ 121, ∀ u ≤ 121, if central h u then
    scale * (Nat.choose 121 h * Nat.choose 121 u) = boxPrice box h u + incident edge h u
  else
    scale * (Nat.choose 121 h * Nat.choose 121 u) < boxPrice box h u + incident edge h u

end WeightedChains.DThree.BitGridReplay
