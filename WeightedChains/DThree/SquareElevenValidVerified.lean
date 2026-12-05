import WeightedChains.DThree.SquareElevenPackedChecks

/-! Kernel verification of the 200,035 packed clique rows of the eleventh square. -/

namespace WeightedChains.DThree.SquareElevenValidVerified
open Lean Elab Command SquareElevenTables SquareElevenChecks SquareElevenPackedChecks SquareTenRows

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

private def ValidRange (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → validAt witness i = true

private theorem range_of_block (lo len : ℕ) (h : validBlock witness lo len = true) :
    ValidRange lo (lo+len) := by
  intro i hlo hhi
  rw [validBlock_eq] at h
  have result := (allIndices_iff ..).mp h (i-lo) (by omega)
  simpa only [show lo+(i-lo)=i by omega] using result

private theorem join {lo mid hi : ℕ} (left : ValidRange lo mid) (right : ValidRange mid hi) :
    ValidRange lo hi := by
  intro i hlo hhi
  exact (lt_or_ge i mid).elim (fun hm ↦ left i hlo hm) (fun hm ↦ right i hm hhi)

/-- Each block has the proof `range_of_block lo len (Eq.refl true)`. Giving the proof term
directly to the kernel performs the numerical reduction once. The interval lemmas then join
in a balanced tree, including the short final block. -/
elab "checkElevenValidRows" : command => do
  let size := 128
  let limit := 200035
  let name (lo hi : Nat) := mkIdent (.str .anonymous s!"validFrom{lo}To{hi}")
  let lit (n : Nat) := Syntax.mkNumLit (toString n)
  let ns ← getCurrNamespace
  let env ← getEnv
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  for lo in [0:limit:size] do
    let len := min size (limit-lo)
    let hi := lo+len
    let decl := mkPrivateName env (ns ++ (name lo hi).getId)
    let type := mkApp2 (mkConst ``ValidRange) (mkNatLit lo) (mkNatLit hi)
    let proof := mkApp3 (mkConst ``range_of_block) (mkNatLit lo) (mkNatLit len) refl
    liftCoreM <| addDecl (.thmDecl {name := decl, levelParams := [], type, value := proof})
  let mut span := size
  while span < limit do
    for q in [:(limit+2*span-1)/(2*span)] do
      let lo := 2*span*q
      let mid := lo+span
      if mid < limit then
        let hi := min limit (mid+span)
        elabCommand (← `(private theorem $(name lo hi) : ValidRange $(lit lo) $(lit hi) :=
          join $(name lo mid) $(name mid hi)))
    span := 2*span

checkElevenValidRows

theorem valid_all (i : ℕ) (hi : i < 200035) : validAt witness i = true :=
  validFrom0To200035 i (Nat.zero_le i) hi

end WeightedChains.DThree.SquareElevenValidVerified
