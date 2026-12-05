import WeightedChains.DThree.SquareElevenPackedChecks

/-! Each group of four second-digit counts is checked against the indicated
clique records. A slice combines these equalities for one first-digit count. -/
namespace WeightedChains.DThree.SquareElevenLinkSlices
open Lean Elab Command SquareElevenTables SquareElevenChecks SquareElevenPackedChecks SquareTenRows

def advance (W : Witness) (a b c amount : ℕ) :=
  if amount = 0 then true else
    let i := typeIndex a b c
    let packed := W.links.read (i/32)
    let off := 16*(i%32)
    let start := field packed off 16
    let count := field packed (off+16) 16-start
    let ids := field packed (528+18*start) (18*count)
    Nat.ble amount (SquareElevenLinks.score (row W) weight (lookup a b c (121-a-b-c)) count numberOfRows ids)

def run (W : Witness) (a q : ℕ) :=
  allIndices (fun j ↦
    let b := q*4+j
    let strip := W.extra.read a / 2^(SquareElevenFace.radixBits*122*b)
    allIndices (fun c ↦ advance W a b c (field strip (SquareElevenFace.radixBits*c) SquareElevenFace.radixBits))
      (121-a-b+1)) (min 4 (122-a-q*4))

theorem run_eq (W : Witness) (a q : ℕ) : run W a q = linkChunk W a q := by
  rw [← batch_eq]
  have each (b c : ℕ) : advance W a b c
      (field (W.extra.read a / 2^(SquareElevenFace.radixBits*122*b)) (SquareElevenFace.radixBits*c)
        SquareElevenFace.radixBits) = link W a b c := by
    simp only [advance, link, field, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add, Nat.mul_assoc]
    split <;> rename_i h
    · rw [h]; rfl
    · rfl
  simp only [run, batch, each]

private theorem link_of_run (a q : ℕ) (h : run witness a q = true) :
    linkChunk witness a q = true :=
  (run_eq witness a q).symm.trans h

elab "verifyElevenLinksAt" a:num : command => do
  let v := a.getNat
  let groups := (125-v)/4
  let bound := Syntax.mkNumLit (toString groups)
  let env ← getEnv
  let ns ← getCurrNamespace
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  for q in [:groups] do
    let name := mkIdent (.str .anonymous s!"link{v}group{q}")
    let g := Syntax.mkNumLit (toString q)
    let checkedName := mkIdent (.str .anonymous s!"rawLink{v}group{q}")
    let decl := mkPrivateName env (ns ++ checkedName.getId)
    let lhs := mkApp3 (mkConst ``linkChunk) (mkConst ``witness) (mkNatLit v) (mkNatLit q)
    let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
    let proof := mkApp3 (mkConst ``link_of_run) (mkNatLit v) (mkNatLit q) refl
    liftCoreM <| addDecl (.thmDecl {name := decl, levelParams := [], type, value := proof})
    elabCommand (← `(@[simp] private theorem $name :
      linkChunk witness $a $g = true := $checkedName))
  let name := mkIdent (.str .anonymous s!"links{v}")
  elabCommand (← `(@[simp] theorem $name : checkLinks witness $a = true := by
    apply @checkLinks_of_chunks witness $a (by norm_num)
    intro q hq
    change q < $bound at hq
    interval_cases q <;> simp))

end WeightedChains.DThree.SquareElevenLinkSlices
