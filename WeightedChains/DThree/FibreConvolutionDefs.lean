import WeightedChains.DThree.FibreTypes
import WeightedChains.DThree.FibreRadix

/-! Integer coefficient convolution for the tenth critical square. -/
namespace WeightedChains.DThree.FibreConvolution
open WeightedChains.DThree.FibreTypes Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000


def common : ℕ := 1150047021227561124229342899795600
def denominator : ℕ := 4722366482869645213696
def localWidth (s : ℕ) : ℕ :=
  [1,10,55,220,705,1902,4455,9240,17205,29050,44803,63460,82885,100110,112035,116304,
    112035,100110,82885,63460,44803,29050,17205,9240,4455,1902,705,220,55,10,1][s]?.getD 0

def rankU (t : Counts) := t 1 + 2 * t 2 + 3 * t 3
def activeWeight (u : Counts) := Nat.multinomial univ u * (common / localWidth (rankU u))
def price (z : Counts → ℕ) (t : Counts) :=
  ∑ u ∈ profiles 10, if u ≤ t then activeWeight u * z (t-u) else 0

def Scored (z : Counts → ℕ) : Prop :=
  ∀ t ∈ profiles 100, if rankU t % 31 = 26
    then price z t ≤ Nat.multinomial univ t * denominator * common
    else Nat.multinomial univ t * denominator * common < price z t

def radixBits : ℕ := 512
def base : ℕ := 2^radixBits
def address (t : Counts) := 101 * t 1 + t 2

def slice (n a : ℕ) (w : Counts → ℕ) :=
  ∑ t ∈ profiles n, if t 0=a then base^(address t)*w t else 0

def multiply (a : ℕ) (z : Counts → ℕ) :=
  ∑ i ∈ range 11, if i ≤ a then slice 10 i activeWeight * slice 90 (a-i) z else 0


end WeightedChains.DThree.FibreConvolution
