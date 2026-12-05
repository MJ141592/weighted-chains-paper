import Mathlib
import Lean

/-! Natural-number witnesses for the eleventh-square certificate. The
preparation script supplies numerals. All proofs about them use the
mathematical checks in the subsequent modules. -/

namespace WeightedChains.DThree.SquareElevenTables

open Lean Meta Elab Term

/-- Low-order address bits select branches. A leaf may contain a packed
block of short records or a single long polynomial coefficient strip. -/
inductive Table where
  | leaf (value : ℕ)
  | fork (even odd : Table)

def Table.read : Table → ℕ → ℕ
  | .leaf value, _ => value
  | .fork even odd, i =>
    if i % 2 = 0 then even.read (i/2) else odd.read (i/2)

structure Witness where
  clique : Table
  links : Table
  edges : Table
  exterior : Table
  extra : Table

private def readNat (data : ByteArray) (lo hi : ℕ) : ℕ :=
  if h : hi ≤ lo+8 then Id.run do
    let mut value := 0
    for i in [0:hi-lo] do
      value := value ||| (data[lo+i]!.toNat <<< (8*i))
    return value
  else
    let mid := (lo+hi)/2
    readNat data lo mid ||| (readNat data mid hi <<< (8*(mid-lo)))
termination_by hi-lo
decreasing_by all_goals omega

private def literalTree (v : Array ℕ) : ℕ → ℕ → ℕ → Expr
  | 0, start, _ => mkApp (mkConst ``Table.leaf) (mkNatLit (v[start]?.getD 0))
  | depth+1, start, step =>
    mkApp2 (mkConst ``Table.fork) (literalTree v depth start (step*2))
      (literalTree v depth (start+step) (step*2))

private def readTable (file : System.FilePath) : TermElabM Expr := do
  let bytes ← IO.FS.readBinFile file
  let mut atByte := 0
  let mut values := #[]
  while atByte < bytes.size do
    let len := readNat bytes atByte (atByte+4)
    atByte := atByte+4
    if atByte+len > bytes.size then throwError "truncated witness literal"
    values := values.push (readNat bytes atByte (atByte+len))
    atByte := atByte+len
  return literalTree values ((values.size-1).log2+1) 0 1

elab "elevenSquareWitness%" : term => do
  let source := System.FilePath.mk (← getFileName)
  let parent (p : System.FilePath) := p.parent.getD "."
  let helper := parent (parent (parent source)) / "notes" / "extension-research" / "d3_square_eleven_pack.py"
  IO.FS.withTempDir fun dest ↦ do
    let process ← IO.Process.output {cmd := "python3", args := #["-B",helper.toString,dest.toString]}
    if process.exitCode != 0 then throwError "literal preparation failed: {process.stderr}"
    let mut trees := #[]
    for name in ["rows.bin","links.bin","edges.bin","exterior.bin","extra.bin"] do
      trees := trees.push (← readTable (dest / name))
    return mkAppN (mkConst ``Witness.mk) trees

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
noncomputable def witness : Witness := elevenSquareWitness%

def numberOfRows := 200035

/-- Lexicographic index of the four-digit count vector, among vectors of mass 121. -/
def typeIndex (a b c : ℕ) :=
  310124 - (124-a)*(123-a)*(122-a)/6 + b*(245-2*a-b)/2+c

def record (W : Witness) (i : ℕ) :=
  (W.clique.read (i/32) >>> (1024*(i%32))) % (2^1024)

def zCode (v : ℕ) := v % 2097152
def slots (v : ℕ) := (v >>> 21) % (2^408)
def weight (v : ℕ) := v >>> 429

def edgeEntry (W : Witness) (a b c l : ℕ) :=
  let i := typeIndex a b c
  (W.edges.read (i/32) >>> (72*(i%32)+18*l)) % 262144

def linkList (W : Witness) (a b c : ℕ) :=
  let i := typeIndex a b c
  let chunk := W.links.read (i/32)
  let o := 16*(i%32)
  let start := (chunk >>> o) % 65536
  let stop := (chunk >>> (o+16)) % 65536
  (chunk >>> (528+18*start)) % (2^(18*(stop-start)))

end WeightedChains.DThree.SquareElevenTables
