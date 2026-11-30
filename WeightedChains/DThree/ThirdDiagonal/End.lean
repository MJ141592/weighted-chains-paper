import WeightedChains.DThree.ThirdDiagonal.Charge

/-! Eliminating the last unit of surplus on n=2k+3. -/

namespace WeightedChains.DThree.ThirdDiagonal
open WeightedChains.Cube WeightedChains.DThree.Truncated WeightedChains.DThree.TwoDiagonals
open WeightedChains.DThree.Eventual Finset
noncomputable section

private def Both {n : ℕ} (x : Word n) := (∃ i, x i=1) ∧ (∃ i, x i=2)

private theorem rev_both {n : ℕ} {x : Word n} (h : Both x) : Both (reflect x) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  exact ⟨⟨j,by apply Fin.ext; rw [reflect_apply,hj]; rfl⟩,⟨i,by apply Fin.ext; rw [reflect_apply,hi]; rfl⟩⟩

private theorem reflect_append {a b : ℕ} (u : Word a) (v : Word b) :
    reflect (Fin.append u v) = Fin.append (reflect u) (reflect v) := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i <;> simp [reflect]

private theorem exclude_ones {s k r : ℕ} (hk : 3 ≤ k) (hs : s=2*k)
    (lo : 3*(2+(1+s)) ≤ 2*r+1) (hi : 2*r ≤ 3*(2+(1+s))+1)
    (F : Finset (Word (2+(1+s)))) (sep : KSeparated (F : Set (Word (2+(1+s)))) k)
    (pin : ∀ x, rank x=r → Both x → x ∈ F) (u : Word (1+s)) (ur : s ≤ rank u) (us : rank u ≤ s+3) :
    Fin.append (fun _ : Fin 2 ↦ (1 : Digit)) u ∉ F := by
  intro mem
  let z : Word 2 := ![1,2]
  have zr : rank z=3 := by simp [rank,z,Fin.sum_univ_two]
  have dimension := dimension_le_rank_add_zeros u
  obtain ⟨v,le,rv,dv⟩ := reachable_rank (R := r-3) (k := k-1) u (by omega)
    (by omega) (by omega) (by omega) (by omega)
  let y := Fin.append z v
  have yr : rank y=r := by rw [show rank y=rank z+rank v from rank_join ..,zr,rv]; omega
  have pairs : Both y := by
    exact ⟨⟨Fin.castAdd (1+s) (0 : Fin 2),by simp [y,z]⟩,⟨Fin.castAdd (1+s) (1 : Fin 2),by simp [y,z]⟩⟩
  have le' : (fun _ : Fin 2 ↦ (1 : Digit)) ≤ z := by intro i; fin_cases i <;> norm_num [z,Fin.le_def]
  have d : hammingDistance (fun _ : Fin 2 ↦ (1 : Digit)) z = 1 := by simp [hammingDistance,differingCoordinates,card_filter,Fin.sum_univ_two,z]
  have ord := join_le le' le
  have ne : Fin.append (fun _ : Fin 2 ↦ (1 : Digit)) u ≠ y := by
    intro q
    have ranks := congrArg rank q
    rw [rank_join,yr,show rank (fun _ : Fin 2 ↦ (1 : Digit))=2 by simp [rank]] at ranks
    omega
  have far := sep mem (pin y yr pairs) ord ne
  dsimp only [y] at far
  rw [dist_join,d] at far
  omega

private def arranged {s : ℕ} (w : Index 1 s) : Word (2+(1+s)) :=
  Fin.append (binaryPath 2 w.2.1.val) (Fin.append (seq 1 w.1.val) (middleWord w.2.2))

private theorem arranged_mon {s : ℕ} (w : Index 1 s) : mon (arranged w)=mon (word w) := by
  simp only [arranged,word,mon_append]; ring

private theorem accepts {s k r : ℕ} (hk : 3 ≤ k) (hs : s=2*k)
    (lo : 3*(2+(1+s)) ≤ 2*r+1) (hi : 2*r ≤ 3*(2+(1+s))+1)
    (F : Finset (Word (2+(1+s)))) (sep : KSeparated (F : Set (Word (2+(1+s)))) k)
    (pin : ∀ x, Both x → (x ∈ F ↔ rank x ≡ r [MOD 3*k+1])) (w : Index 1 s) (mem : arranged w ∈ F) :
    rank (arranged w) ≡ r [MOD 3*k+1] := by
  let a := binaryPath 2 w.2.1.val
  let b := middleWord w.2.2
  let t := seq 1 w.1.val
  let u := Fin.append t b
  have left (i : Fin 2) : arranged w (Fin.castAdd (1+s) i) = a i := by simp [arranged,a]
  have right (i : Fin s) : arranged w (Fin.natAdd 2 (Fin.natAdd 1 i)) = b i := by simp [arranged,b]
  have abin (i) : a i=1 ∨ a i=2 := by dsimp [a,binaryPath]; split <;> simp
  have bbin (i) : b i=1 ∨ b i=2 := by
    dsimp [b,middleWord]
    rcases (show (w.2.2 i).val=0 ∨ (w.2.2 i).val=1 by have := (w.2.2 i).isLt; omega) with e | e
    · left; apply Fin.ext; simp [e]
    · right; apply Fin.ext; simp [e]
  have tr := rank_le t
  have ur : rank u=rank t+rank b := rank_join t b
  have middle (x) (rx : rank x=r) (pa : Both x) := (pin x pa).mpr (rx ▸ Nat.ModEq.refl _)
  by_cases h : Both (arranged w)
  · exact (pin _ h).mp mem
  exfalso
  change Fin.append a u ∈ F at mem
  by_cases some : ∃ i, arranged w i=1
  · have no (i) : arranged w i ≠ 2 := fun e ↦ h ⟨some,⟨i,e⟩⟩
    have za : a=(fun _ ↦ 1) := funext fun i ↦ (abin i).resolve_right (fun e ↦ no _ ((left i).trans e))
    have zb : b=(fun _ ↦ 1) := funext fun i ↦ (bbin i).resolve_right (fun e ↦ no _ ((right i).trans e))
    rw [za] at mem
    rw [zb,show rank (fun _ : Fin s ↦ (1 : Digit))=s by simp [rank]] at ur
    exact exclude_ones hk hs lo hi F sep middle u (by omega) (by omega) mem
  · have no (i) : arranged w i ≠ 1 := fun e ↦ some ⟨i,e⟩
    have za : a=(fun _ ↦ 2) := funext fun i ↦ (abin i).resolve_left (fun e ↦ no _ ((left i).trans e))
    have zb : b=(fun _ ↦ 2) := funext fun i ↦ (bbin i).resolve_left (fun e ↦ no _ ((right i).trans e))
    rw [za] at mem
    rw [zb,show rank (fun _ : Fin s ↦ (2 : Digit))=s*2 by simp [rank]] at ur
    have revpin (x : Word (2+(1+s))) (rx : rank x=(2+(1+s))*3-r) (pa : Both x) : x ∈ reflectFinset F := by
      apply mem_reflectFinset_iff.mpr
      apply middle _ _ (rev_both pa)
      rw [rank_reflect,rx]; omega
    have rm := (mem_reflectFinset_iff (s := F) (x := reflect (Fin.append (fun _ : Fin 2 ↦ (2 : Digit)) u))).mpr
      (by simpa only [reflect_reflect] using mem)
    rw [reflect_append,show reflect (fun _ : Fin 2 ↦ (2 : Digit))=(fun _ ↦ 1) by funext i; apply Fin.ext; rw [reflect_apply]; rfl] at rm
    have rankU := rank_reflect u
    exact exclude_ones hk hs (by omega) (by omega) (reflectFinset F) (kSeparated_reflectFinset sep) revpin
      (reflect u) (by omega) (by omega) rm

private theorem pinned_cost {n k r s : ℕ} (hk : 3 ≤ k) (hn : n=2+(1+s)) (hs : s=2*k)
    (mid : r=lowerMiddleRank n 3 ∨ r=upperMiddleRank n 3)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k)
    (pin : ∀ x, (∃ i, x i=1) → (∃ i, x i=2) → (x ∈ B ↔ rank x ≡ r [MOD 3*k+1])) :
    excess B k (exceptional 1 s) ≤ 0 := by
  subst n
  let A := univ.filter (fun x : Word (2+(1+s)) ↦ rank x ≡ r [MOD 3*k+1])
  have symmetric : score A (exceptional 1 s)=score (lowerResidueFinset (2+(1+s)) 3 k) (exceptional 1 s) := by
    rcases mid with h | h
    · dsimp only [A]; rw [h]; rfl
    · dsimp only [A]; rw [h]
      change score (upperResidueFinset _ 3 k) _=score (lowerResidueFinset _ 3 k) _
      rw [show 2+(1+s)=1+(2+s) by omega]
      exact shape_symmetric ..
  apply sub_nonpos.mpr
  apply Int.ofNat_le.mpr
  rw [← symmetric,← profile]
  simp only [map_sum]
  apply sum_le_sum
  intro w _
  rw [← arranged_mon,score_mon,score_mon]
  apply sum_le_sum
  intro p _
  let F := univ.filter fun x ↦ Diagonal.rotate p x ∈ B
  have sf : KSeparated (F : Set (Word (2+(1+s)))) k := by
    intro x y hx hy le ne
    have q := sep (mem_filter.mp hx).2 (mem_filter.mp hy).2 (fun i ↦ le (p i))
      (fun e ↦ ne ((Diagonal.rotate p).injective e))
    rwa [Diagonal.rotate_distance] at q
  have rule (x : Word (2+(1+s))) (pa : Both x) : x ∈ F ↔ rank x ≡ r [MOD 3*k+1] := by
    obtain ⟨⟨i,ei⟩,⟨j,ej⟩⟩ := pa
    have q := pin (Diagonal.rotate p x) ⟨p.symm i,by simpa [Diagonal.rotate] using ei⟩
      ⟨p.symm j,by simpa [Diagonal.rotate] using ej⟩
    simpa [F,rotate_rank] using q
  have mm : 3*(2+(1+s)) ≤ 2*r+1 ∧ 2*r ≤ 3*(2+(1+s))+1 := by
    rcases mid with h | h <;> dsimp [lowerMiddleRank,upperMiddleRank] at h <;> omega
  by_cases mem : Diagonal.rotate p (arranged w) ∈ B
  · have hr := accepts hk hs mm.1 mm.2 F sf rule w (mem_filter.mpr ⟨mem_univ _,mem⟩)
    simp [Diagonal.marks,A,rotate_rank,mem,hr]
  · simp [Diagonal.marks,mem]

/-- The central residue maximizes cardinality for every separation on the third diagonal. -/
theorem cardinality {k : ℕ} (hk : 2 ≤ k) (B : Finset (Word (2*k+3)))
    (sep : KSeparated (B : Set (Word (2*k+3))) k) :
    B.card ≤ (lowerResidueFinset (2*k+3) 3 k).card := by
  rcases eq_or_lt_of_le hk with e | three
  · subst k; exact (PathPolynomial.two_cardinality_and_uniqueness (by norm_num) B sep).1
  let m := 2*k
  let n := 2*k+3
  let A := lowerResidueFinset n 3 k
  let E := X 1*X 2
  have middleLe : excess B k (E*letters^(m+1)) ≤ 0 := by
    have h := fibre_bound (by omega : 0 < k) (m := m+1) (by dsimp [m]; omega) B sep (middlePair 1)
      (by simp [middlePair_rank])
    simp only [middlePair_mon,pow_one] at h
    exact sub_nonpos.mpr (Int.ofNat_le.mpr h)
  have aggregate := surplus hk B sep
  have paired := paired_charge hk B sep
  have single := cost (j := 1) (s := m) hk (by omega) (by dsimp [m]; omega)
    (by dsimp [m]; omega) B sep
  have count : excess B k (letters^n) = (Orders n : ℤ)*((B.card : ℤ)-A.card) := by
    change (score B (letters^(2*k+3)) : ℤ)-score (lowerResidueFinset (2*k+3) 3 k) (letters^(2*k+3)) = _
    rw [full_score B,full_score (lowerResidueFinset (2*k+3) 3 k)]
    simp only [Nat.cast_mul,Orders,A,n]; ring
  by_contra! gain
  have pos : 0 < (Orders n : ℤ) := by exact_mod_cast Fintype.card_pos (α := Diagonal.Perm n)
  have one : (1:ℤ) ≤ (B.card : ℤ)-A.card := by change A.card < B.card at gain; omega
  have lower := mul_le_mul_of_nonneg_left one pos.le
  rw [mul_one,← count] at lower
  change excess B k (letters^n) ≤ excess B k (pair*letters^(m+1))+
    excess B k (E*letters^(m+1))+excess B k (pair*exceptional 0 (m-1))+excess B k (exceptional 1 m) at aggregate
  change excess B k (pair*letters^(m+1))+excess B k (pair*exceptional 0 (m-1)) ≤ 0 at paired
  change excess B k (exceptional 1 m) ≤ (Orders n : ℤ) at single
  have sat : excess B k (E*letters^(m+1))=0 := by omega
  obtain ⟨r,mid,pin⟩ := middle_pair_rigid hk B sep sat
  have final := pinned_cost (s := m) three (by dsimp [m]; omega) rfl mid B sep pin
  change excess B k (exceptional 1 m) ≤ 0 at final
  omega


/-- The exhibited residue is separated and has largest cardinality
uniformly through the third diagonal. -/
theorem extremal_through_third {n k : ℕ} (hk : 2 ≤ k) (hn : n ≤ 2*k+3) :
    KSeparated (lowerResidueFinset n 3 k : Set (Word n)) k ∧
      ∀ B : Finset (Word n), KSeparated (B : Set (Word n)) k →
        B.card ≤ (lowerResidueFinset n 3 k).card := by
  refine ⟨?_,?_⟩
  · intro x y hx hy
    exact lowerResidueFamily_kSeparated n 3 k (mem_lowerResidueFinset_iff.mp hx)
      (mem_lowerResidueFinset_iff.mp hy)
  · intro B sep
    rcases eq_or_lt_of_le hn with e | e
    · subst n; exact cardinality hk B sep
    · exact TwoDiagonals.cardinality (by omega) (by omega) B sep

end
end WeightedChains.DThree.ThirdDiagonal
