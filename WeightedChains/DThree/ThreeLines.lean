import WeightedChains.DThree.SixPhases

/-!
# Three-coordinate rigidity

A signed array on a ternary cube with zero line sums, nonnegative except
on two consecutive ranks, vanishes. Test against a quadratic in the rank,
then isolate a cell of the remaining two diagonals using two half-lines.
The result applies to either of the alphabets 012 and 123 in a word.
-/

namespace WeightedChains.DThree.SquareCover
open WeightedChains.Cube Eventual Finset
noncomputable section

private theorem two_diagonals (w : Fin 3 → Fin 3 → ℝ) (r : ℤ)
    (rows : ∀ a, ∑ b, w a b = 0) (cols : ∀ b, ∑ a, w a b = 0)
    (supp : ∀ a b, w a b ≠ 0 → (a.val:ℤ)+b.val = r ∨ (a.val:ℤ)+b.val = r+1) :
    ∀ a b, w a b = 0 := by
  intro x y
  by_contra ne
  have hxy := supp x y ne
  let cut (a b : Fin 3) : Prop :=
    if (x.val:ℤ)+y.val = r then a ≤ b else b ≤ a
  classical
  let f (a : Fin 3) : ℝ := if cut a x then 1 else 0
  let g (b : Fin 3) : ℝ := if cut b y then 0 else 1
  have isolate (a b : Fin 3) :
      (f a - g b) * w a b = if a = x ∧ b = y then w x y else 0 := by
    by_cases h : a = x ∧ b = y
    · obtain ⟨rfl,rfl⟩ := h
      simp [f,g,cut]
    rw [if_neg h]
    by_cases hw : w a b = 0
    · simp [hw]
    have hab := supp a b hw
    have same : cut a x ↔ ¬cut b y := by unfold cut; split <;> omega
    simp [f,g,same,ite_not]
  have total : ∑ a, ∑ b, (f a - g b) * w a b = 0 := by
    simp only [sub_mul,sum_sub_distrib,←mul_sum,rows,mul_zero,sum_neg_distrib,zero_sub,neg_eq_zero]
    rw [sum_comm]
    simp only [←mul_sum,cols,mul_zero,sum_const_zero]
  exact ne (by simpa [isolate,ite_and] using total)

/-- Any quadratic in the rank is a sum of three functions each independent
of one coordinate. Its pairing with an array of zero line sums vanishes. -/
private theorem annihilate (w : Fin 3 → Fin 3 → Fin 3 → ℝ) (r : ℝ)
    (x : ∀ b c, ∑ a, w a b c = 0)
    (y : ∀ a c, ∑ b, w a b c = 0)
    (z : ∀ a b, ∑ c, w a b c = 0) :
    ∑ a, ∑ b, ∑ c, ((a.val:ℝ)+b.val+c.val-r) * (a.val+b.val+c.val-r-1) * w a b c = 0 := by
  let A (a b : Fin 3) := ((a.val:ℝ)+b.val-r) * (a.val+b.val-r-1)
  let B (a c : Fin 3) := (c.val:ℝ)*(c.val + 2*a.val - 2*r - 1)
  let C (b c : Fin 3) := 2*(b.val:ℝ)*c.val
  have split (a b c : Fin 3) :
      ((a.val:ℝ)+b.val+c.val-r) * (a.val+b.val+c.val-r-1) = A a b + B a c + C b c := by
    unfold A B C
    ring
  have byY (a : Fin 3) : ∑ b, ∑ c, B a c * w a b c = 0 := by
    rw [sum_comm]
    simp only [←mul_sum,y,mul_zero,sum_const_zero]
  simp only [split,add_mul,sum_add_distrib,←mul_sum,z,mul_zero,byY,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  rw [sum_comm]
  simp only [←mul_sum,x,mul_zero,sum_const_zero]

theorem ternary_rigidity (w : Fin 3 → Fin 3 → Fin 3 → ℝ) (r : ℤ)
    (x : ∀ b c, ∑ a, w a b c = 0)
    (y : ∀ a c, ∑ b, w a b c = 0)
    (z : ∀ a b, ∑ c, w a b c = 0)
    (sign : ∀ a b c, w a b c < 0 →
      (a.val:ℤ)+b.val+c.val = r ∨ (a.val:ℤ)+b.val+c.val = r+1) :
    ∀ a b c, w a b c = 0 := by
  let Q (a b c : Fin 3) := ((a.val:ℝ)+b.val+c.val-r) * (a.val+b.val+c.val-r-1)
  have pos (a b c : Fin 3) (h : ¬ ((a.val:ℤ)+b.val+c.val = r ∨ (a.val:ℤ)+b.val+c.val = r+1)) :
      0 < Q a b c := by
    have : (a.val:ℤ)+b.val+c.val < r ∨ (a.val:ℤ)+b.val+c.val > r+1 := by omega
    unfold Q
    have he : (a.val:ℝ)+b.val+c.val < r ∨ (a.val:ℝ)+b.val+c.val > (r:ℝ)+1 := by
      exact_mod_cast this
    rcases he with hh|hh
    · apply mul_pos_of_neg_of_neg <;> linarith
    · apply mul_pos <;> linarith
  have nn (a b c : Fin 3) : 0 ≤ Q a b c * w a b c := by
    by_cases h : (a.val:ℤ)+b.val+c.val = r ∨ (a.val:ℤ)+b.val+c.val = r+1
    · have eq : (a.val:ℝ)+b.val+c.val = r ∨ (a.val:ℝ)+b.val+c.val = (r:ℝ)+1 := by
        exact_mod_cast h
      unfold Q
      rcases eq with eq|eq <;> rw [eq] <;> simp
    exact mul_nonneg (pos a b c h).le (le_of_not_gt (mt (sign a b c) h))
  have total : ∑ a, ∑ b, ∑ c, Q a b c * w a b c = 0 := annihilate w r x y z
  have cell (a b c : Fin 3) : Q a b c * w a b c = 0 := by
    have row := (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sum_nonneg fun b _ ↦
      sum_nonneg fun c _ ↦ nn a b c)).mp total a (mem_univ _)
    have line := (sum_eq_zero_iff_of_nonneg (fun b _ ↦ sum_nonneg fun c _ ↦
      nn a b c)).mp row b (mem_univ _)
    exact (sum_eq_zero_iff_of_nonneg (fun c _ ↦ nn a b c)).mp line c (mem_univ _)
  intro a
  apply two_diagonals (w a) (r-a.val) (z a) (y a)
  intro b c ne
  have := (mul_eq_zero.mp (cell a b c)).resolve_right ne
  by_contra h
  exact (pos a b c (by omega)).ne' this

variable {n k : ℕ}

/-- Lifting a modular peak pair in a box of rank span six. The shift by
one before taking the representative also handles a pair across zero. -/
private theorem lift_peaks (hk : 3 ≤ k) (n : ℕ) (base : Phase k) :
    ∃ r : ℤ, ∀ j : ℕ, j ≤ 6 → Peak n (base + (j:Phase k)) →
      (j:ℤ) = r ∨ (j:ℤ) = r+1 := by
  let p : Phase k := lowerMiddleRank n 3
  let z := p - base + 1
  refine ⟨(z.val:ℤ)-1,fun j hj h ↦ ?_⟩
  have near : base + (j:Phase k) = p ∨ base + (j:Phase k) = p + 1 := by
    rcases h with h|h
    · exact Or.inl h
    have : upperMiddleRank n 3 = lowerMiddleRank n 3 ∨
        upperMiddleRank n 3 = lowerMiddleRank n 3 + 1 := by
      unfold upperMiddleRank lowerMiddleRank
      omega
    rcases this with e|e <;> rw [e] at h
    · exact Or.inl h
    · exact Or.inr (by simpa [p] using h)
  have val (t : ℕ) (ht : t ≤ 7) (htz : z = (t : Phase k)) : z.val = t := by
    rw [htz,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rcases near with e|e
  · have := val (j+1) (by omega) (by unfold z; rw [←e,Nat.cast_add,Nat.cast_one]; ring)
    omega
  · have := val j (by omega) (by unfold z; linear_combination -e)
    omega

/-- Offset zero uses 012, offset one uses 123. -/
def digit (s : Fin 2) (a : Fin 3) : Digit := ⟨a.val+s.val,by omega⟩

def line (s : Fin 2) (x : Word n) (i : Fin n) (a : Fin 3) : Word n :=
  Function.update x i (digit s a)

def side (x : Word n) : Fin 2 := if typeOf x 0 ≤ typeOf x 3 then 1 else 0

private theorem enough (hn : 5 ≤ n) (x : Word n) :
    2 < #{i | ∃ a, x i = digit (side x) a} := by
  let U := univ.filter (fun i ↦ x i = 0)
  let V := univ.filter (fun i ↦ x i = 3)
  have dis : Disjoint U V := disjoint_left.mpr fun i hi hj ↦ by
    have h := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    have he : (0:ℕ) = 3 := congrArg Fin.val h
    omega
  have size : #U + #V ≤ n := by
    rw [←card_union_of_disjoint dis]
    simpa using card_le_univ (U ∪ V)
  have hold (d : Digit) (small : 2*(#{i | x i = d}) ≤ n)
      (inc : ∀ t : Digit, t ≠ d → ∃ a, t = digit (side x) a) :
      2 < #{i | ∃ a, x i = digit (side x) a} := by
    have tot := card_filter_add_card_filter_not (s := univ) (fun i ↦ x i = d)
    rw [card_univ, Fintype.card_fin] at tot
    exact lt_of_lt_of_le (b := #{i | ¬ x i = d}) (by omega)
      (card_le_card (monotone_filter_right _ fun i _ h ↦ inc _ h))
  change typeOf x 0 + typeOf x 3 ≤ n at size
  by_cases h : typeOf x 0 ≤ typeOf x 3
  · apply hold 0 (show 2 * typeOf x 0 ≤ n by omega)
    intro t ht
    have : t.val ≠ 0 := fun e ↦ ht (Fin.ext e)
    refine ⟨⟨t.val-1,by omega⟩,Fin.ext ?_⟩
    simp [side,h,digit]
    omega
  · apply hold 3 (show 2 * typeOf x 3 ≤ n by omega)
    intro t ht
    have : t.val ≠ 3 := fun e ↦ ht (Fin.ext e)
    refine ⟨⟨t.val,by omega⟩,Fin.ext ?_⟩
    simp [side,h,digit]

private theorem line_rank (s : Fin 2) (x : Word n) (i : Fin n) (a : Fin 3) :
    rank (line s x i a) + (x i).val = rank x + (a.val+s.val) := by
  have h (j : Fin n) : (line s x i a j).val + (if j=i then (x i).val else 0) =
      (x j).val + (if j=i then a.val+s.val else 0) := by
    by_cases e : j=i
    · subst j; simp [line,digit,Nat.add_comm]
    · simp [line,e]
  simpa [rank,sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun j _ ↦ h j)

/-- It suffices to test one side at a time. A line may cross the
interface between the two sides, in which case some entries are zero. -/
theorem line_rigidity (hn : 5 ≤ n) (hk : 3 ≤ k) (s : Fin 2) (v : Word n → ℝ)
    (sums : ∀ x i, ∑ a, v (line s x i a) = 0)
    (neg : ∀ x, v x < 0 → Peak n (phase k x)) (x : Word n) (sx : side x = s) : v x = 0 := by
  subst s
  let s := side x
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ := two_lt_card.mp (enough hn x)
  obtain ⟨u,hu⟩ := (mem_filter.mp hi).2
  obtain ⟨w,hw⟩ := (mem_filter.mp hj).2
  obtain ⟨t,ht⟩ := (mem_filter.mp hl).2
  let F (a b c : Fin 3) := line s (line s (line s x i a) j b) l c
  have ranks (a b c) : rank (F a b c) + (x i).val + (x j).val + (x l).val =
      rank x + (a.val+b.val+c.val) + 3*s.val := by
    have hi' := line_rank s x i a
    have hj' := line_rank s (line s x i a) j b
    have hl' := line_rank s (line s (line s x i a) j b) l c
    unfold F line at *
    simp only [Function.update_of_ne ij.symm,Function.update_of_ne il.symm,
      Function.update_of_ne jl.symm] at hj' hl'
    omega
  obtain ⟨r,hr⟩ := lift_peaks hk n (phase k (F 0 0 0))
  have hit (a b c) (h : v (F a b c) < 0) :
      (a.val:ℤ)+b.val+c.val = r ∨ (a.val:ℤ)+b.val+c.val = r+1 := by
    have base := ranks 0 0 0
    simp only [Fin.val_zero] at base
    have e : rank (F a b c) = rank (F 0 0 0) + (a.val+b.val+c.val) := by
      have := ranks a b c
      omega
    have hp := neg _ h
    rw [phase,e,Nat.cast_add] at hp
    simpa only [Nat.cast_add] using hr _ (by omega) hp
  have first (b c) : ∑ a, v (F a b c) = 0 := by
    convert sums (line s (line s x j b) l c) i using 1
    apply sum_congr rfl
    intro a _
    unfold F line
    rw [Function.update_comm ij,Function.update_comm il]
  have second (a c) : ∑ b, v (F a b c) = 0 := by
    convert sums (line s (line s x i a) l c) j using 1
    apply sum_congr rfl
    intro b _
    unfold F line
    rw [Function.update_comm jl]
  have h := ternary_rigidity (fun a b c ↦ v (F a b c)) r first second
    (fun a b ↦ sums _ _) hit u w t
  simpa only [F,s,line,←hu,←hw,←ht,Function.update_eq_self] using h

end
end WeightedChains.DThree.SquareCover
