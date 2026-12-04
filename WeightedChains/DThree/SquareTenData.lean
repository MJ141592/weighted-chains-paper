import WeightedChains.DThree.SquareTenRows
import Lean

/-! The packed numbers below are existential witnesses. The external helper
only prepares their literal representation. Each sign, size bound and
reconstruction equation is proved by kernel reduction. -/
namespace WeightedChains.DThree.SquareTenData
open Lean Meta Elab Term Command SquareTenRows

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

/-- Read arbitrary natural-number witnesses efficiently as ordinary Lean
numerals. The surrounding arithmetic proofs validate them independently. -/
elab "squareTenExterior%" : term => do
  let source := System.FilePath.mk (← getFileName)
  let parent (p : System.FilePath) := p.parent.getD "."
  let helper := parent (parent (parent source)) / "notes" / "extension-research" / "d3_square_ten_pack.py"
  IO.FS.withTempDir fun dest ↦ do
    let result ← IO.Process.output {cmd := "python3", args := #[helper.toString,dest.toString]}
    if result.exitCode != 0 then throwError "exterior literal preparation failed: {result.stderr}"
    let mut values := #[]
    for i in [:91] do
      let bytes ← IO.FS.readBinFile (dest / s!"{i}.bin")
      values := values.push (mkNatLit (readNat bytes 0 bytes.size))
    mkListLit (mkConst ``Nat) values.toList

private noncomputable def literals : List ℕ := squareTenExterior%
noncomputable def raw (a : ℕ) := literals[a]?.getD 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
set_option Elab.async false

/-- Generate one small independent proof term for each exterior degree. -/
elab "verifySquareTenRows" : command => do
  for a in [:101] do
    let name := mkIdent (.str .anonymous s!"squareTenRow{a}")
    let num := Syntax.mkNumLit (toString a)
    elabCommand (← `(@[simp] private theorem $name : checked raw $num = true := by rfl))

verifySquareTenRows

theorem all_checked (a : ℕ) (ha : a≤100) : checked raw a = true := by
  interval_cases a <;> simp

end WeightedChains.DThree.SquareTenData
