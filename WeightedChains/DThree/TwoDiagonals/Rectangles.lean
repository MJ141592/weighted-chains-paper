import WeightedChains.DThree.Truncated.Main

/-! A rectangular path tiling with a bound on the number of changing coordinates. -/

namespace WeightedChains.DThree.TwoDiagonals
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial
open WeightedChains.SupportBands WeightedChains.DThree.Truncated Finset
noncomputable section

def binaryPath (e h : ℕ) : Word e := fun i ↦ if i.val < h then 2 else 1

theorem binary_mono {e h i : ℕ} (le : h ≤ i) : binaryPath e h ≤ binaryPath e i := by
  intro a
  simp only [binaryPath]
  by_cases u : a.val < h
  · simp [u,show a.val < i by omega]
  · by_cases h' : a.val < i
    · simpa only [if_neg u,if_pos h'] using (show (1 : Digit) ≤ 2 by change 1 ≤ (2:ℕ); omega)
    · simp [u,h']

private theorem binary_zero (e : ℕ) : binaryPath e 0 = fun _ ↦ 1 := by
  funext i; simp [binaryPath]

private theorem binary_cons (e h : ℕ) :
    binaryPath (e+1) (h+1) = Fin.cons 2 (binaryPath e h) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [binaryPath]

theorem binary_rank {e h : ℕ} (lim : h ≤ e) : rank (binaryPath e h) = e+h := by
  induction e generalizing h with
  | zero =>
    have z : h = 0 := by omega
    simp [rank,z]
  | succ e ih =>
    cases h with
    | zero => simp [binary_zero,rank]
    | succ h =>
      rw [binary_cons,show rank (Fin.cons 2 (binaryPath e h) : Word (e+1)) =
        2+rank (binaryPath e h) by simp [rank,Fin.sum_univ_succ],ih (by omega)]
      omega

def binaryPoly (e : ℕ) : Poly := homogeneous (X 1) (X 2) e

theorem binary_profile (e : ℕ) :
    ∑ h ∈ range (e+1), mon (binaryPath e h) = binaryPoly e := by
  induction e with
  | zero => simp [binaryPoly,homogeneous,mon]
  | succ e ih =>
    rw [sum_range_succ',binary_zero]
    simp_rw [binary_cons,mon_cons,← mul_sum,ih]
    simp [mon,binaryPoly,homogeneous,add_comm]

/-- A terminal rank representing the lower central residue above the entire cube. -/
def topRank (n k : ℕ) := lowerMiddleRank n 3 + (3*k+1)*(3*n)

theorem le_top (n k : ℕ) (x : Word n) : rank x ≤ topRank n k := by
  have a := rank_le x
  have b : 3*n ≤ (3*k+1)*(3*n) := Nat.le_mul_of_pos_left _ (by omega)
  dsimp [topRank]; omega

theorem trunc_top (n k : ℕ) : truncated n 3 k (topRank n k) = lowerResidueFinset n 3 k := by
  ext x
  simp only [truncated,lowerResidueFinset,mem_filter,mem_univ,true_and,le_top]
  simp [topRank,Nat.ModEq,Nat.mul_comm k 3,Nat.add_mod]

/-- In a grid of lengths p and e ≥ p, tile b moves e-p steps in the second
coordinate when its first coordinate equals p-b. -/
def tile (p e i y : ℕ) : ℕ :=
  if e < p then y else min y (p-i) + (y-(p-i+(e-p)))

private theorem tile_properties {p e i y i' y' : ℕ} (a : i ≤ p) (_b : y ≤ e)
    (c : i' ≤ p) (_d : y' ≤ e) (ht : tile p e i y = tile p e i' y')
    (order : i+y ≤ i'+y') :
    i ≤ i' ∧ y ≤ y' ∧ y'-y ≤ e-p := by
  unfold tile at ht
  split at ht <;> omega

private theorem tile_bound {p e i y : ℕ} (a : i ≤ p) (b : y ≤ e) :
    tile p e i y ≤ min p e := by unfold tile; split <;> omega

/-- The ranks in tile b form the whole interval from b to b+max(p,e). -/
private theorem tile_middle {p e m b : ℕ} (lo : b ≤ m) (hi : m ≤ b+max p e)
    (hb : b ≤ min p e) :
    ∃ i ≤ p, ∃ y ≤ e, i+y=m ∧ tile p e i y = b := by
  by_cases h : e < p
  · exact ⟨m-b,by omega,b,by omega,by omega,by simp [tile,h]⟩
  · let i := min (m-b) (p-b) + (m-b-(p-b+(e-p)))
    exact ⟨i,by dsimp [i]; omega,m-i,by dsimp [i]; omega,by dsimp [i]; omega,
      by simp only [tile,if_neg h]; dsimp [i]; omega⟩

private def grid {a : ℕ} (j e : ℕ) (z : Word a) (v : ℕ × ℕ) :
    Word (j+(e+a)) := Fin.append (seq j v.1) (Fin.append (binaryPath e v.2) z)

/-- A grid meeting the global middle across every tile is paid for by that layer.
The free digits in the suffix may be arbitrary. -/
theorem rectangle_to {j e a k : ℕ} (B : Finset (Word (j+(e+a))))
    (sep : KSeparated (B : Set (Word (j+(e+a)))) k) (z : Word a)
    (budget : j+(e-3*j) ≤ k)
    (accept : ℕ → Prop) [DecidablePred accept]
    (hit : ∀ b ≤ min (3*j) e, ∃ m, b ≤ m ∧ m ≤ b+max (3*j) e ∧ accept (e+rank z+m)) :
    score B (pathPoly j*binaryPoly e*mon z) ≤
      score (univ.filter fun x : Word (j+(e+a)) ↦ accept (rank x)) (pathPoly j*binaryPoly e*mon z) := by
  classical
  let T := (range (3*j+1)).product (range (e+1))
  let v := grid j e z
  have profile : (∑ w ∈ T, mon (v w)) = pathPoly j*binaryPoly e*mon z := by
    trans ∑ i ∈ range (3*j+1), ∑ h ∈ range (e+1), mon (v (i,h))
    · exact sum_product _ _ (fun w : ℕ × ℕ ↦ mon (v w))
    simp only [v,grid,mon_append]
    simp only [← mul_sum,← sum_mul,binary_profile,seq_profile]
    ring
  rw [← profile]
  apply compare_shape_to B sep (fun x _ ↦ rank_le x) _ (by intro p x; simp [rotate_rank])
  intro F hF _
  let I := T.filter fun w ↦ v w ∈ F
  let J := T.filter fun w ↦ accept (rank (v w))
  simp only [mem_filter,mem_univ,true_and]
  change I.card ≤ J.card
  let label (w : ℕ × ℕ) := tile (3*j) e w.1 w.2
  have bounds {w : ℕ × ℕ} (hw : w ∈ T) : w.1 ≤ 3*j ∧ w.2 ≤ e :=
    ⟨Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hw).1),
     Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hw).2)⟩
  have rk {w : ℕ × ℕ} (hw : w ∈ T) : rank (v w) = w.1+(e+w.2)+rank z := by
    simp only [v,grid,rank_join,seq_rank _ _ (bounds hw).1,binary_rank (bounds hw).2]
    omega
  have inject : Set.InjOn label (I : Set (ℕ × ℕ)) := by
    have ordered (w u : ℕ × ℕ) (hw : w ∈ I) (hu : u ∈ I) (eq : label w = label u)
        (ord : w.1+w.2 ≤ u.1+u.2) : w=u := by
      obtain ⟨wt,wf⟩ := mem_filter.mp hw
      obtain ⟨ut,uf⟩ := mem_filter.mp hu
      obtain ⟨ix,iy,dy⟩ := tile_properties (bounds wt).1 (bounds wt).2 (bounds ut).1 (bounds ut).2 eq ord
      have le : v w ≤ v u := join_le (seq_mono ix) (join_le (binary_mono iy) le_rfl)
      have dist : hammingDistance (v w) (v u) ≤ k := by
        simp only [v,grid,dist_join,Eventual.dist_self,add_zero]
        have first := dist_bound (seq j w.1) (seq j u.1)
        have second := WeightedChains.DThree.distance_le_rank_sub (binary_mono (e := e) iy)
        rw [binary_rank (bounds wt).2,binary_rank (bounds ut).2] at second
        omega
      have ev : v w = v u := by by_contra ne; exact dist.not_gt (hF wf uf le ne)
      have rr := congrArg rank ev
      rw [rk wt,rk ut] at rr
      exact Prod.ext (by omega) (by omega)
    intro w hw u hu eq
    rcases le_total (w.1+w.2) (u.1+u.2) with ord | ord
    · exact ordered w u hw hu eq ord
    · exact (ordered u w hu hw eq.symm ord).symm
  have sub : I.image label ⊆ J.image label := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    have lim := bounds (mem_filter.mp hw).1
    obtain ⟨m,mb,me,hit⟩ := hit _ (tile_bound lim.1 lim.2)
    obtain ⟨i,ip,y,ye,mid,lab⟩ := tile_middle mb me (tile_bound lim.1 lim.2)
    have hT : (i,y) ∈ T := mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    refine mem_image.mpr ⟨(i,y),mem_filter.mpr ⟨hT,?_⟩,lab⟩
    have hr := rk hT
    change rank (v (i,y)) = i+(e+y)+rank z at hr
    rwa [show rank (v (i,y)) = e+rank z+m by omega]
  calc I.card = (I.image label).card := (card_image_of_injOn inject).symm
       _ ≤ (J.image label).card := card_le_card sub
       _ ≤ J.card := card_image_le


/-- If the ordinary middle crosses every tile, the central residue pays for the grid. -/
theorem rectangle {j e a k : ℕ} (B : Finset (Word (j+(e+a))))
    (sep : KSeparated (B : Set (Word (j+(e+a)))) k) (z : Word a)
    (budget : j+(e-3*j) ≤ k)
    (lo : e+rank z+min (3*j) e ≤ lowerMiddleRank (j+(e+a)) 3)
    (hi : lowerMiddleRank (j+(e+a)) 3 ≤ e+rank z+max (3*j) e) :
    score B (pathPoly j*binaryPoly e*mon z) ≤
      score (lowerResidueFinset (j+(e+a)) 3 k) (pathPoly j*binaryPoly e*mon z) := by
  apply rectangle_to B sep z budget (fun r ↦ r ≡ lowerMiddleRank (j+(e+a)) 3 [MOD 3*k+1])
  intro b hb
  let m := lowerMiddleRank (j+(e+a)) 3-(e+rank z)
  refine ⟨m,by dsimp [m]; omega,by dsimp [m]; omega,?_⟩
  rw [show e+rank z+m=lowerMiddleRank (j+(e+a)) 3 by dsimp [m]; omega]

end
end WeightedChains.DThree.TwoDiagonals
