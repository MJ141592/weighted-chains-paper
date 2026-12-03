import WeightedChains.DThree.Eventual.Residues

/-! A modular rank shift depending on the whole high-bit vector is rigid
once the common unchanged low bits can realize every phase. -/
namespace WeightedChains.DThree.BitPatternFibres

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section
variable {n k : ℕ}

/-- The full vector of high bits of the four-letter word. -/
def highMask (x : Word n) (i : Fin n) : Fin 2 := ⟨(x i).val / 2, by have := (x i).isLt; omega⟩

/-- One arbitrary phase for each high-bit pattern, plus the number of low bits set. -/
def colour (F : (Fin n → Fin 2) → Phase k) (x : Word n) : Phase k :=
  F (highMask x) + ∑ i, (((x i).val % 2 : ℕ) : Phase k)

private def base (F : (Fin n → Fin 2) → Phase k) (x : Word n) (D : Finset (Fin n)) : Phase k :=
  F (highMask x) + ∑ i ∈ D, (((x i).val % 2 : ℕ) : Phase k)

private theorem split_colour (F : (Fin n → Fin 2) → Phase k) (x : Word n) (D : Finset (Fin n)) :
    colour F x = base F x D + ∑ i ∈ Dᶜ, (((x i).val % 2 : ℕ) : Phase k) := by
  unfold colour base; rw [add_assoc,sum_add_sum_compl]

private def replaceLow (D U : Finset (Fin n)) (x : Word n) : Word n := fun i ↦
  if i∈D then x i else
    ⟨2*((x i).val / 2) + if i∈U then 1 else 0, by have := (x i).isLt; split <;> omega⟩

private theorem shifted (F : (Fin n → Fin 2) → Phase k) (x : Word n)
    {D U : Finset (Fin n)} (outside : U⊆Dᶜ) :
    colour F (replaceLow D U x) = base F x D + U.card := by
  classical
  have high : highMask (replaceLow D U x) = highMask x := by
    funext i; apply Fin.ext; by_cases hi : i∈D
    · simp [highMask,replaceLow,hi]
    · by_cases hu : i∈U <;> simp [highMask,replaceLow,hi,hu]
      omega
  have be : base F (replaceLow D U x) D = base F x D := by
    unfold base; rw [high]; congr 1; exact sum_congr rfl fun j hj ↦ by simp [replaceLow,hj]
  rw [split_colour,be]
  congr 1
  have bits (i : Fin n) (hi : i∈Dᶜ) :
      ((((replaceLow D U x i).val % 2 : ℕ) : Phase k)) = if i∈U then 1 else 0 := by
    by_cases hu : i∈U <;> simp [replaceLow,mem_compl.mp hi,hu]
  rw [sum_congr rfl bits,sum_boole]
  rw [filter_mem_eq_inter,inter_eq_right.mpr outside]

/-- Separation of a single shifted low-bit phase forces separation of every
colour. Identical low bits off the differing coordinates can set the common
colour of any candidate conflict to the prescribed target. -/
theorem all_colours_separated (F : (Fin n → Fin 2) → Phase k) (r : Phase k) (hn : 4*k≤n)
    (sep : KSeparated {x | colour F x=r} k) (s : Phase k) : KSeparated {x | colour F x=s} k := by
  classical
  intro x y xs ys xy ne
  by_contra! small
  let D := differingCoordinates x y
  have cardD : D.card ≤ k := small
  have agree {i : Fin n} (h : i∉D) : x i=y i := by simpa [D,differingCoordinates] using h
  have tail : (∑ i ∈ Dᶜ, (((x i).val % 2 : ℕ) : Phase k)) = ∑ i ∈ Dᶜ, (((y i).val % 2 : ℕ) : Phase k) :=
    sum_congr rfl fun i hi ↦ by rw [agree (mem_compl.mp hi)]
  have bx : base F x D=base F y D := by
    have eq : colour F x=colour F y := xs.trans ys.symm
    rw [split_colour F x D,split_colour F y D,tail] at eq; exact add_right_cancel eq
  let t := r-base F x D
  have lt := ZMod.val_lt t
  have room : t.val≤Dᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq room
  have ax : colour F (replaceLow D U x)=r := by rw [shifted F x sub,sz,ZMod.natCast_zmod_val]; simp [t]
  have ay : colour F (replaceLow D U y)=r := by rwa [shifted F y sub,← bx,← shifted F x sub]
  have preserve (i : Fin n) (hi : i∉D) : replaceLow D U x i=replaceLow D U y i := by
    simp [replaceLow,hi,agree hi]
  have le : replaceLow D U x ≤ replaceLow D U y := by
    intro i; by_cases hi : i∈D
    · simpa [replaceLow,hi] using xy i
    · exact (preserve _ hi).le
  have neq : replaceLow D U x ≠ replaceLow D U y := by
    intro e; apply ne; funext i; by_cases hi : i∈D
    · simpa [replaceLow,hi] using congrFun e i
    · exact agree hi
  have near : differingCoordinates (replaceLow D U x) (replaceLow D U y) ⊆ D := by
    intro i hi; by_contra out; exact (mem_filter.mp hi).2 (preserve _ out)
  exact (not_lt_of_ge ((card_le_card near).trans cardD)) (sep ax ay le neq)

/-- Arbitrary high-bit-pattern-dependent choices of a single modular low-bit
weight must coincide with an ordinary four-letter rank residue. -/
theorem eq_rank_fibre (F : (Fin n → Fin 2) → Phase k) (r : Phase k) (hk : 2≤k) (hn : 4*k≤n)
    (sep : KSeparated {x | colour F x=r} k) :
    ∃ a, univ.filter (fun x ↦ colour F x=r) = family n k a :=
  colour_class_eq_residue hk (by omega) (colour F) (ZMod.card _) (all_colours_separated F r hn sep) r

end
end WeightedChains.DThree.BitPatternFibres
