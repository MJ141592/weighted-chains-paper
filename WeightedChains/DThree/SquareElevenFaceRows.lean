import WeightedChains.DThree.BitGridReplayDefs
import WeightedChains.DThree.SquareTenRows

/-! Packed exterior rows and integer coverage tests for the eleventh square. -/

namespace WeightedChains.DThree.SquareElevenFace
open FibreTypes Finset
open SquareTenRows (rowSum allIndices mult4)

abbrev common := BitGridReplay.common
abbrev localWidth := BitGridReplay.width
abbrev rankU := FibreConvolution.rankU
abbrev radixBits := FibreConvolution.radixBits
abbrev base := FibreConvolution.base

def scale : ℕ := 2 * common * 10^12

def recip (u : Counts) : ℕ := common / localWidth (rankU u)

def activeWeight (u : Counts) : ℕ := Nat.multinomial univ u * recip u

/-- Total face incidence of a word type, after clearing the rank widths. -/
def price (z : Counts → ℕ) (t : Counts) : ℕ :=
  ∑ u ∈ profiles 11, if u ≤ t then activeWeight u * z (t-u) else 0

def active (a b c : ℕ) : ℕ :=
  mult4 11 a b c * (common / localWidth (b + 2*c + 3*(11-a-b-c)))

/-- The fourth count is determined by the total. After fixing the first
count, the address of the two remaining counts is `122*b+c`. -/
def entry (v b c : ℕ) : ℕ := ((v >>> (radixBits*122*b)) >>> (radixBits*c)) % base

def exterior (raw : ℕ → ℕ) (t : Counts) : ℕ := entry (raw (t 0)) (t 1) (t 2)

def encode (n a : ℕ) (w : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  if a ≤ n then rowSum (fun b ↦
    (rowSum (fun c ↦ w a b c <<< (radixBits*c)) (n-a-b+1)) <<< (radixBits*122*b)) (n-a+1)
  else 0

def product (raw : ℕ → ℕ) (a : ℕ) : ℕ :=
  rowSum (fun i ↦ if i ≤ a then encode 11 i active * raw (a-i) else 0) 12

def smallEntries (raw : ℕ → ℕ) (a : ℕ) : Bool :=
  allIndices (fun b ↦
    let strip := raw a >>> (radixBits*122*b)
    allIndices (fun c ↦ Nat.blt ((strip >>> (radixBits*c)) % base) (2^300)) (110-a-b+1))
    (110-a+1)

/-- The two central phases use weak coverage. All other types require strict
coverage. The extra contribution is read separately from the convolution. -/
def signs (v e a : ℕ) : Bool := allIndices (fun b ↦
  let strip := v >>> (radixBits*122*b)
  let extra := e >>> (radixBits*122*b)
  allIndices (fun c ↦
    let r := (b + 2*c + 3*(121-a-b-c)) % 34
    let target := scale * mult4 121 a b c
    let covered := ((strip >>> (radixBits*c)) % base) + ((extra >>> (radixBits*c)) % base)
    if r = 11 ∨ r = 12 then Nat.ble target covered else Nat.blt target covered)
    (121-a-b+1)) (121-a+1)

def checked (raw extra : ℕ → ℕ) (a : ℕ) : Bool :=
  (encode 110 a (fun i b c ↦ entry (raw i) b c) == raw a) &&
    smallEntries raw a && signs (product raw a) (extra a) a

/-- Sum of the exterior weights at a fixed first count. -/
def faceSum (raw : ℕ → ℕ) (a : ℕ) : ℕ :=
  rowSum (fun b ↦
    let strip := raw a >>> (radixBits*122*b)
    rowSum (fun c ↦ (strip >>> (radixBits*c)) % base) (110-a-b+1)) (110-a+1)

theorem sum_exterior (raw : ℕ → ℕ) :
    ∑ t ∈ profiles 110, exterior raw t = rowSum (faceSum raw) 111 := by
  rw [sum_profiles]
  simp only [faceSum, SquareTenRows.rowSum_eq]
  rfl

end WeightedChains.DThree.SquareElevenFace
