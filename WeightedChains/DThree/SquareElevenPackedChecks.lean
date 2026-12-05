import WeightedChains.DThree.SquareElevenChecks

/-! Division by a literal power of two lets the kernel extract wide fields
without expanding a recursive right shift. -/

namespace WeightedChains.DThree.SquareElevenPackedChecks
open SquareElevenTables SquareElevenChecks SquareTenRows
set_option exponentiation.threshold 1024

def field (n off bits : ℕ) := n / 2^off % 2^bits

def row (W : Witness) (i : ℕ) := field (W.clique.read (i/32)) (1024*(i%32)) 1024

theorem row_eq (W : Witness) (i : ℕ) : row W i = record W i := by
  simp only [row, field, record, Nat.shiftRight_eq_div_pow]

def validBlock (W : Witness) (lo len : ℕ) :=
  allIndices (fun j ↦ let v := row W (lo+j); SquareElevenRow.valid (zCode v) (slots v)) len

theorem validBlock_eq (W : Witness) (lo len : ℕ) :
    validBlock W lo len = checkBlock W lo len := by
  simp only [validBlock, checkBlock, validAt, row_eq]

def link (W : Witness) (a b c : ℕ) :=
  let i := typeIndex a b c
  let packed := W.links.read (i/32)
  let off := 16*(i%32)
  let start := field packed off 16
  let stop := field packed (off+16) 16
  let count := stop-start
  let ids := field packed (528+18*start) (18*count)
  let amount := field (W.extra.read a) (SquareElevenFace.radixBits * (122*b+c)) SquareElevenFace.radixBits
  Nat.ble amount (SquareElevenLinks.score (row W) weight (lookup a b c (121-a-b-c)) count numberOfRows ids)

theorem link_eq (W : Witness) (a b c : ℕ) : link W a b c = linksAt W a b c := by
  have eq : row W = record W := funext (row_eq W)
  simp only [link, linksAt, eq, linkCount, linkList, field, Nat.shiftRight_eq_div_pow,
    SquareElevenFace.entry, SquareElevenFace.base, FibreConvolution.base, Nat.div_div_eq_div_mul,
    ← pow_add, Nat.mul_add, Nat.mul_assoc]
  rfl

def batch (W : Witness) (a q : ℕ) :=
  allIndices (fun j ↦ let b := q*4+j; allIndices (link W a b) (121-a-b+1)) (min 4 (122-a-q*4))

theorem batch_eq (W : Witness) (a q : ℕ) : batch W a q = linkChunk W a q := by
  have eq : link W a = linksAt W a := funext fun b ↦ funext (link_eq W a b)
  simp only [batch, linkChunk, eq]

end WeightedChains.DThree.SquareElevenPackedChecks
