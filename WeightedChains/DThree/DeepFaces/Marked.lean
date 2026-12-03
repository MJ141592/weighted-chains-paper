import WeightedChains.DThree.DeepFaces.Planting

/-! A marked ambient word forces a deficit on every compatible orientation. -/

namespace WeightedChains.DThree.DeepFaces
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Truncated
open WeightedChains.DThree.TwoDiagonals Finset
noncomputable section

def rotateBack {n : ℕ} (F : Finset (Word n)) (p : Diagonal.Perm n) : Finset (Word n) :=
  univ.filter fun w ↦ Diagonal.rotate p w ∈ F

theorem rotateBack_separated {n k : ℕ} (F : Finset (Word n)) (p : Diagonal.Perm n)
    (sep : KSeparated (F : Set (Word n)) k) :
    KSeparated (rotateBack F p : Set (Word n)) k := by
  intro a b ha hb le ne
  have far := sep (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun i ↦ le (p i))
    (fun h ↦ ne ((Diagonal.rotate p).injective h))
  rwa [Diagonal.rotate_distance] at far

def onesIndex (m t : ℕ) (j : Fin t) : Fin (m+(t+t)) := Fin.natAdd m (Fin.castAdd t j)

theorem marked_compatible {m t : ℕ} (F : Finset (Word (m+(t+t)))) (p : Diagonal.Perm (m+(t+t)))
    {w : Word (m+(t+t))} (hw : w ∈ F) (i : Fin (m+(t+t))) (hi : 1 ≤ w i)
    (other : ∀ j, j ≠ i → w j=2) {a : Fin t} (pos : p i=onesIndex m t a) :
    ∃ z : Word t, (fun _ ↦ 1) ≤ z ∧
      Fin.append (fun _ : Fin m ↦ (2 : Digit)) (Fin.append z (fun _ : Fin t ↦ 2)) ∈ rotateBack F p := by
  let z : Word t := fun h ↦ w (p.symm (onesIndex m t h))
  refine ⟨z,?_,?_⟩
  · intro h
    by_cases eq : p.symm (onesIndex m t h)=i
    · simpa [z,eq] using hi
    · simp [z,other _ eq]
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h : Fin.append (fun _ : Fin m ↦ (2 : Digit)) (Fin.append z (fun _ : Fin t ↦ 2)) =
        (Diagonal.rotate p).symm w := by
      funext l
      refine Fin.addCases (fun j ↦ ?_) (fun h ↦ ?_) l
      · have ne : p.symm (Fin.castAdd (t+t) j) ≠ i := by
          intro e
          have eq := congrArg p e
          rw [Equiv.apply_symm_apply,pos] at eq
          have hval := congrArg Fin.val eq
          change j.val = m + a.val at hval
          omega
        change _ = w (p.symm (Fin.castAdd _ j))
        simp [other _ ne]
      · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) h
        · simp [Diagonal.rotate,z,onesIndex]
        · have ne : p.symm (Fin.natAdd m (Fin.natAdd t j)) ≠ i := by
            intro e
            have eq := congrArg p e
            rw [Equiv.apply_symm_apply,pos] at eq
            have hval := congrArg Fin.val eq
            change m+(t+j.val) = m+a.val at hval
            omega
          change _ = w (p.symm (Fin.natAdd m (Fin.natAdd t j)))
          rw [other _ ne]
          simp only [Fin.append_right]
    rwa [h,Equiv.apply_symm_apply]

/-- A permutation placing the marked coordinate in the planted block of ones
forces an even terminal face below its optimal size by at least fourteen. -/
theorem marked_even {t k : ℕ} (F : Finset (Word (10+(t+t)))) (p : Diagonal.Perm (10+(t+t)))
    (sep : KSeparated (F : Set (Word (10+(t+t)))) k) (large : 10≤k) (budget : 3+t≤k)
    {w : Word (10+(t+t))} (hw : w ∈ F) (i : Fin (10+(t+t))) (hi : 1 ≤ w i)
    (other : ∀ j, j ≠ i → w j=2) {a : Fin t} (pos : p i=onesIndex 10 t a) :
    (planted (rotateBack F p)).card+14 ≤ 116304 := by
  obtain ⟨z,above,point⟩ := marked_compatible F p hw i hi other pos
  exact planted_even _ (rotateBack_separated F p sep) large budget z above point

/-- The corresponding loss in an odd terminal face is at least four. -/
theorem marked_odd {t k : ℕ} (F : Finset (Word (11+(t+t)))) (p : Diagonal.Perm (11+(t+t)))
    (sep : KSeparated (F : Set (Word (11+(t+t)))) k) (large : 11≤k) (budget : 4+t≤k)
    {w : Word (11+(t+t))} (hw : w ∈ F) (i : Fin (11+(t+t))) (hi : 1 ≤ w i)
    (other : ∀ j, j ≠ i → w j=2) {a : Fin t} (pos : p i=onesIndex 11 t a) :
    (planted (rotateBack F p)).card+4 ≤ 440484 := by
  obtain ⟨z,above,point⟩ := marked_compatible F p hw i hi other pos
  exact planted_odd _ (rotateBack_separated F p sep) large budget z above point

end
end WeightedChains.DThree.DeepFaces
