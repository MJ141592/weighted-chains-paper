import WeightedChains.DThree.PathPolynomial.Local
import Lean

/-! Read the integer witnesses as ordinary Lean numerals. The elaborator
only encodes input data. The coefficient inequalities are separate theorems. -/

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

private def inputText : String :=
  include_str ".."/".."/".."/"notes"/"extension-research"/"d3-two-path-masses.txt"

-- Pack the five labelled path weights into one natural at each outside type.
private def encodeTable (s : String) : Array (Array ℕ) := Id.run do
  let lines := (s.splitOn "\n").toArray
  let mut pos := 0
  let mut table := #[#[],#[]]
  for n in [2:27] do
    if lines[pos]! != toString n then panic! "missing dimension"
    pos := pos+1
    let m := n-2
    let mut block := #[]
    for a in [:m+1] do
      for b in [:m-a+1] do
        for c in [:m-a-b+1] do
          let d := m-a-b-c
          let stab := a.factorial*b.factorial*c.factorial*d.factorial
          let words := (lines[pos]!.splitOn " ").toArray
          if words.size != 5 then panic! "incorrect number of path masses"
          let mut row := 0
          for t in [:5] do
            let v := words[t]!.toNat! * stab
            if v == 0 || v > 2^128 then panic! "invalid square-path mass"
            row := row + ((v-1) <<< (128*t))
          block := block.push row
          pos := pos+1
    table := table.push block
  return table

private inductive PackedTree where
  | leaf (value : ℕ)
  | branch (even odd : PackedTree)

private def probe : ℕ → PackedTree → ℕ → ℕ
  | 0, .leaf v, _ => v
  | 0, .branch _ _, _ => 0
  | _+1, .leaf v, _ => v
  | d+1, .branch l r, i => probe d (if i%2=0 then l else r) (i/2)

open Lean in
private def makeTree : ℕ → Array Expr → Expr
  | 0, xs => xs[0]?.getD (mkApp (mkConst ``PackedTree.leaf) (mkNatLit 0))
  | depth+1, xs => Id.run do
  if xs.size ≤ 1 then return xs[0]?.getD (mkApp (mkConst ``PackedTree.leaf) (mkNatLit 0))
  let mut even := #[]
  let mut odd := #[]
  for i in [:xs.size] do
    if i%2=0 then even := even.push xs[i]! else odd := odd.push xs[i]!
  return mkApp2 (mkConst ``PackedTree.branch) (makeTree depth even) (makeTree depth odd)

open Lean Elab Term in
elab "squarePathNumerals" : term => do
  let mut rows := #[]
  for data in encodeTable inputText do
    let vals := data.map fun v ↦ mkApp (mkConst ``PackedTree.leaf) (mkNatLit v)
    rows := rows.push (makeTree 15 vals)
  -- Pad the dimension tree to a fixed depth; its leaves are themselves trees of packed chunks.
  while rows.size < 32 do rows := rows.push (mkApp (mkConst ``PackedTree.leaf) (mkNatLit 0))
  return makeTree 5 rows

noncomputable section

set_option maxRecDepth 1000000 in
private def packed : PackedTree := squarePathNumerals

private def chooseThree (v : ℕ) := v*(v-1)*(v-2)/6
private def chooseTwo (v : ℕ) := v*(v-1)/2

def rowIndex (m a b c : ℕ) : ℕ :=
  chooseThree (m+3) - chooseThree (m-a+3) + (chooseTwo (m-a+2) - chooseTwo (m-a-b+2)) + c

def packedAt (n a b c : ℕ) : ℕ :=
  probe 20 packed (n+32*rowIndex (n-2) a b c)

def packedRow (n : ℕ) (z : Counts) : ℕ := packedAt n (z 0) (z 1) (z 2)

def unpack (row : ℕ) (t : Fin 5) : ℕ := (row >>> (128*t.val)) % 2^128 + 1

def certificate (n : ℕ) (z : Counts) (t : Fin 5) : ℕ := unpack (packedRow n z) t

theorem certificate_pos (n : ℕ) (z : Counts) (t : Fin 5) : 0 < certificate n z t :=
  Nat.succ_pos _

/-- Minimum weighted incidence in each finite dimension. -/
def threshold (n : ℕ) : ℕ :=
  8 * n.factorial * (if n=3 ∨ n=4 then 2 else if n=12 then 262144 else 1024)

end
end WeightedChains.DThree.PathPolynomial
