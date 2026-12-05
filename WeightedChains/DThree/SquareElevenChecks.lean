import WeightedChains.DThree.SquareElevenLinks
import WeightedChains.DThree.SquareElevenTables
import WeightedChains.DThree.SquareElevenRow
import WeightedChains.DThree.SquareElevenFaceRows

/-! Executable checks and soundness for the incidence lists of explicit
cliques in the eleventh square. Every list is checked against its clique
rows. In particular two copies of an index cannot contribute twice. -/

namespace WeightedChains.DThree.SquareElevenChecks
open WeightedChains.DThree.FibreTypes SquareElevenTables SquareTenRows Finset

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev Index := Fin 200035
def fullRow (W : Witness) (i : Index) :=
  let v := record W i
  SquareElevenRow.row (zCode v) (slots v)
def rowWeight (W : Witness) (i : Index) := weight (record W i)
def validAt (W : Witness) (i : ℕ) :=
  let v := record W i
  SquareElevenRow.valid (zCode v) (slots v)
def checkBlock (W : Witness) (start len : ℕ) :=
  allIndices (fun j ↦ validAt W (start+j)) len

def lookup (a b c d : ℕ) (v : ℕ) :=
  SquareElevenRow.contains (zCode v) (slots v) a b c d

/-- The packed offsets give the number of listed incidences without
computing the binary logarithm of a long integer. -/
def linkCount (W : Witness) (a b c : ℕ) :=
  let i := typeIndex a b c
  let chunk := W.links.read (i/32)
  let o := 16*(i%32)
  (chunk >>> (o+16)) % 65536 - (chunk >>> o) % 65536

def linksAt (W : Witness) (a b c : ℕ) :=
  let packed := linkList W a b c
  let d := 121-a-b-c
  Nat.ble (SquareElevenFace.entry (W.extra.read a) b c)
    (SquareElevenLinks.score (record W) weight (lookup a b c d)
      (linkCount W a b c) numberOfRows packed)

def checkLinks (W : Witness) (a : ℕ) :=
  allIndices (fun b ↦ allIndices (linksAt W a b) (121-a-b+1)) (121-a+1)

/-- One group of at most four consecutive second-count values. -/
def linkChunk (W : Witness) (a q : ℕ) :=
  allIndices (fun j ↦
    let b := q*4+j
    allIndices (linksAt W a b) (121-a-b+1)) (min 4 (122-a-q*4))

theorem checkLinks_of_chunks {W : Witness} {a : ℕ} (ha : a ≤ 121)
    (chunks : ∀ q < (125-a)/4, linkChunk W a q = true) : checkLinks W a = true := by
  apply (allIndices_iff ..).mpr
  intro b hb
  have block := chunks (b/4) (by omega)
  have result := (allIndices_iff ..).mp block (b%4) (by omega)
  simpa only [show b/4*4+b%4=b by omega] using result

theorem realized {W : Witness} (ok : ∀ i < 200035, validAt W i = true) (i : Index) :
    SquareOrbitCover.Realizable 121 11 (fullRow W i) :=
  SquareElevenRow.realizable (ok i i.isLt)

theorem extra_le {W : Witness} (ok : ∀ i < 200035, validAt W i = true)
    (checked : ∀ a ≤ 121, checkLinks W a = true)
    (t : Counts) (ht : t ∈ profiles 121) :
    SquareElevenFace.exterior W.extra.read t ≤
      ∑ i : Index, if t ∈ fullRow W i then rowWeight W i else 0 := by
  have total : ∑ i, t i = 121 := (mem_filter.mp ht).2
  have h := (Fin.sum_univ_four t).symm.trans total
  have d : 121-t 0-t 1-t 2 = t 3 := by omega
  have layer := checked (t 0) (by omega)
  unfold checkLinks at layer
  have col := (allIndices_iff ..).mp layer (t 1) (by omega)
  have test := (allIndices_iff ..).mp col (t 2) (by omega)
  unfold linksAt at test
  have cell := Nat.ble_eq.mp test
  simp only [d] at cell
  let hit := lookup (t 0) (t 1) (t 2) (t 3)
  have inc := SquareElevenLinks.score_le (record W) weight hit
    (linkCount W (t 0) (t 1) (t 2)) numberOfRows (linkList W (t 0) (t 1) (t 2))
  apply le_trans (le_trans cell inc)
  rw [← Fin.sum_univ_eq_sum_range]
  apply le_of_eq; apply sum_congr rfl
  intro i _
  have iff := SquareElevenRow.contains_iff (ok i i.isLt) t
  change (if lookup (t 0) (t 1) (t 2) (t 3) (record W i) then _ else 0) = _
  by_cases member : t ∈ SquareElevenRow.row (zCode (record W i)) (slots (record W i))
  · exact (if_pos (iff.mpr member)).trans (if_pos member).symm
  · exact (if_neg (fun h ↦ member (iff.mp h))).trans (if_neg member).symm

end WeightedChains.DThree.SquareElevenChecks
