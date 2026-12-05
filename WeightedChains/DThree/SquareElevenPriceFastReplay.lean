import WeightedChains.DThree.SquareElevenPriceFast

/-! Generate proofs with a shared convolution value per slice and a bounded
radix strip per row. Each supplied numerator is checked by kernel reduction. -/

namespace WeightedChains.DThree.SquareElevenPriceFast
open Lean Elab Command SquareElevenFace SquareElevenTables
open SquareTenRows (allIndices allIndices_iff)

private def exteriorAt (a v b : ℕ) := exteriorStrip a b (strip v b)

private def priceAt (a p e b : ℕ) := priceStrip a b (strip p b) (strip e b)

private theorem exteriorAt_of (a v b s : ℕ) (hs : strip v b = s)
    (ok : exteriorStrip a b s = true) : exteriorAt a v b = true := by
  simpa only [exteriorAt, hs] using ok

private theorem priceAt_of (a p e b s t : ℕ) (hs : strip p b = s) (ht : strip e b = t)
    (ok : priceStrip a b s t = true) : priceAt a p e b = true := by
  simpa only [priceAt, hs, ht] using ok

private theorem next (f : ℕ → Bool) (n : ℕ) (previous : allIndices f n = true) (here : f n = true) :
    allIndices f (n+1) = true := by simp only [allIndices, previous, here, Bool.and_self]

private noncomputable def fromAt (lo i : ℕ) := checked witness.exterior.read witness.extra.read (lo+i)

def PriceRange (lo hi : ℕ) := ∀ a, lo ≤ a → a < hi →
  checked witness.exterior.read witness.extra.read a = true

private theorem range_of_all (lo len : ℕ) (ok : allIndices (fromAt lo) len = true) :
    PriceRange lo (lo+len) := by
  intro a hlo hhi
  have h := (allIndices_iff ..).mp ok (a-lo) (by omega)
  simpa only [fromAt, Nat.add_sub_of_le hlo] using h

private def literalAt? : Expr → Nat → Option Nat
  | .app (.const ``Table.leaf _) value, _ => (Meta.Sym.getNatValue? value).run
  | .app (.app (.const ``Table.fork _) left) right, i =>
    if i%2 = 0 then literalAt? left (i/2) else literalAt? right (i/2)
  | _, _ => none

private def tableEntries (tree : Expr) : CommandElabM (Array Nat) := do
  let mut values := #[]
  for i in [:122] do
    let some v := literalAt? tree i | throwError "expected a packed natural number at index {i}"
    values := values.push v
  return values

private def trueRefl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
private def natRefl (v : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) v
private def eqTrue (t : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) t (mkConst ``Bool.true)
private def extend (f : Expr) (i : Nat) (previous top : Expr) :=
  mkApp4 (mkConst ``next) f (mkRawNatLit i) previous top

private def addProof (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl (.thmDecl { name, levelParams := [], type, value })

/-- Supply one literal per bounded strip. The proof of `of_strips` recovers
the polynomial and all cell comparisons from these checked equalities. -/
private def sliceProof (raw extra : Expr) (extRows addRows : Array Nat) (a : Nat) : Expr := Id.run do
  let v := extRows[a]!
  let e := addRows[a]!
  let p := SquareElevenFace.product (fun i ↦ extRows[i]!) a
  let al := mkRawNatLit a
  let vl := mkRawNatLit v
  let el := mkRawNatLit e
  let pl := mkRawNatLit p
  let factor := radixBits*122
  let stripLit (x b : Nat) := mkRawNatLit ((x >>> (factor*b)) % (2^factor))
  let exteriorFn := mkApp2 (mkConst ``exteriorAt) al vl
  let mut extProof := trueRefl
  for b in [:110-a+1] do
    let s := stripLit v b
    let top := mkAppN (mkConst ``exteriorAt_of)
      #[al, vl, mkRawNatLit b, s, natRefl s, trueRefl]
    extProof := extend exteriorFn b extProof top
  let priceFn := mkApp3 (mkConst ``priceAt) al pl el
  let mut priceProof := trueRefl
  for b in [:121-a+1] do
    let s := stripLit p b
    let t := stripLit e b
    let top := mkAppN (mkConst ``priceAt_of)
      #[al, pl, el, mkRawNatLit b, s, t, natRefl s, natRefl t, trueRefl]
    priceProof := extend priceFn b priceProof top
  return mkAppN (mkConst ``of_strips)
    #[raw, extra, al, vl, el, pl, natRefl vl, natRefl el, natRefl pl, trueRefl, extProof, priceProof]

elab "verifyElevenPrices " name:ident " from " low:num " until " high:num : command => do
  let lo := low.getNat
  let hi := high.getNat
  unless lo < hi && hi ≤ 122 do throwError "expected a nonempty subrange of the 122 slices"
  let values := (← getConstInfoDefn ``witness).value.getAppArgs
  let extRows ← tableEntries values[3]!
  let addRows ← tableEntries values[4]!
  let raw := mkApp (mkConst ``Table.read) (mkApp (mkConst ``Witness.exterior) (mkConst ``witness))
  let extra := mkApp (mkConst ``Table.read) (mkApp (mkConst ``Witness.extra) (mkConst ``witness))
  let ns ← getCurrNamespace
  let env ← getEnv
  let pred := mkApp (mkConst ``fromAt) (mkRawNatLit lo)
  let mut allProof := trueRefl
  for a in [lo:hi] do
    let sliceName := mkPrivateName env (ns ++ .str .anonymous s!"priceSlice{a}")
    let type := eqTrue (mkApp3 (mkConst ``checked) raw extra (mkRawNatLit a))
    addProof sliceName type (sliceProof raw extra extRows addRows a)
    allProof := extend pred (a-lo) allProof (mkConst sliceName)
  addProof (ns ++ name.getId) (mkApp2 (mkConst ``PriceRange) (mkRawNatLit lo) (mkRawNatLit hi))
    (mkApp3 (mkConst ``range_of_all) (mkRawNatLit lo) (mkRawNatLit (hi-lo)) allProof)

end WeightedChains.DThree.SquareElevenPriceFast
