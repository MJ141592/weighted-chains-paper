import WeightedChains.DThree.Diagonal.MiddleEdges

/-! Coordinate averaging for labelled families. -/

namespace WeightedChains.DThree.Diagonal

open WeightedChains.Cube Finset
noncomputable section

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def rotate {n : ℕ} (p : Perm n) : Word n ≃ Word n where
  toFun x := x ∘ p
  invFun x := x ∘ p.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem rotate_distance {n : ℕ} (p : Perm n) (x y : Word n) :
    hammingDistance (rotate p x) (rotate p y) = hammingDistance x y := by
  simp only [hammingDistance,differingCoordinates,card_filter]
  exact Equiv.sum_comp p (fun i ↦ if x i ≠ y i then (1:ℕ) else 0)

def marks {n : ℕ} (B : Finset (Word n)) (p : Perm n) (x : Word n) : ℕ :=
  if rotate p x ∈ B then 1 else 0

def orbitSum {n : ℕ} (B : Finset (Word n)) (x : Word n) : ℕ := ∑ p : Perm n, marks B p x

theorem sum_orbit {n : ℕ} (B : Finset (Word n)) :
    ∑ x, orbitSum B x = Fintype.card (Perm n)*B.card := by
  unfold orbitSum
  rw [sum_comm]
  have each (p : Perm n) : ∑ x, marks B p x = B.card := by
    unfold marks
    rw [(rotate p).sum_comp (fun x ↦ if x ∈ B then (1:ℕ) else 0)]
    simp
  simp [each]

private def splitFibres {n : ℕ} (x : Word n) : (Σ j : Fin 4, {i : Fin n // x i=j}) ≃ Fin n where
  toFun p := p.2
  invFun i := ⟨x i,i,rfl⟩
  left_inv := by rintro ⟨j,i,h⟩; subst j; rfl
  right_inv _ := rfl

theorem orbitSum_same_type {n : ℕ} (B : Finset (Word n)) {x y : Word n}
    (h : ∀ j, typeOf x j = typeOf y j) : orbitSum B x = orbitSum B y := by
  let e (j : Fin 4) : {i : Fin n // x i=j} ≃ {i : Fin n // y i=j} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype,typeOf] using h j)
  let p := (splitFibres x).symm.trans ((Equiv.sigmaCongrRight e).trans (splitFibres y))
  have he (i : Fin n) : x i = y (p i) := ((e (x i) ⟨i,rfl⟩).property).symm
  have hx : x = rotate p y := funext he
  rw [hx]
  exact Equiv.sum_comp (Equiv.mulLeft p) (fun q ↦ marks B q y)

end
end WeightedChains.DThree.Diagonal
