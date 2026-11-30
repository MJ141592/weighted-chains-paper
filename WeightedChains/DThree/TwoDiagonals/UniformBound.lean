import WeightedChains.DThree.TwoDiagonals.Main

/-! A finite upper bound with no restriction on the dimension or separation. -/

namespace WeightedChains.DThree.TwoDiagonals
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial
open WeightedChains.SupportBands WeightedChains.DThree.Truncated Finset
noncomputable section

def localResidue (n k j : ℕ) : Finset (Word n) :=
  univ.filter fun x ↦ rank x ≡ lowerMiddleRank n 3 [MOD k+2*j+1]

private theorem offset (u c M : ℕ) (pos : 0 < M) : ∃ i < M, u+i ≡ c [MOD M] := by
  let h := c+M*u
  have le : u ≤ h := by have := Nat.le_mul_of_pos_left u pos; dsimp [h]; omega
  refine ⟨(h-u)%M,Nat.mod_lt _ pos,?_⟩
  have mod : (h-u)%M ≡ h-u [MOD M] := by simp [Nat.ModEq]
  have hm : h ≡ c [MOD M] := by simp [h,Nat.ModEq,Nat.add_mod]
  exact (mod.add_left u).trans (by simpa only [Nat.add_sub_of_le le] using hm)

/-- Each surviving mixed term is bounded by the central residue of its own
period k+2j+1, in every dimension. -/
theorem mixed_from {n s t j k l u e : ℕ} (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (dim : s+2*t+j=n) (width : j < k)
    (size : l+2*u+e=s) (limit : e ≤ k+2*j) :
    score B (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j) ≤
      score (localResidue n k j) (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j) := by
  let A := localResidue n k j
  let P (f : Poly) := score B (f*pair^t*pathPoly j) ≤ score A (f*pair^t*pathPoly j)
  apply binary_from (X 1) (X 2) (s := s) (L := k+2*j) (by omega) P
  · intro f g hf hg
    dsimp only [P] at *
    simpa only [add_mul,map_add] using (show score B (f*pair^t*pathPoly j) +
      score B (g*pair^t*pathPoly j) ≤ _ from Nat.add_le_add hf hg)
  · intro l u e eq bound term
    obtain rfl : n=j+(e+(l+((u+u)+(t+t)))) := by omega
    change score B (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j) ≤
      score A (middle^l*(X 1*X 2)^u*binaryPoly e*pair^t*pathPoly j)
    rw [← grid_sum,map_sum,map_sum]
    apply sum_le_sum
    intro v _
    apply rectangle_to B sep _ (by omega) (fun r ↦ r ≡ lowerMiddleRank _ 3 [MOD k+2*j+1])
    intro b hb
    let c := lowerMiddleRank (j+(e+(l+((u+u)+(t+t))))) 3
    let w := e+rank (frozen u t v)
    change ∃ h, b ≤ h ∧ h ≤ b+max (3*j) e ∧ w+h ≡ c [MOD k+2*j+1]
    rcases term with fixed | full
    · have rv := rank_le v
      have rw : w = e+(l+rank v+3*u+3*t) := by simp [w,frozen_rank]
      have low : w+min (3*j) e ≤ c := by dsimp [c,lowerMiddleRank]; omega
      have high : c ≤ w+max (3*j) e := by dsimp [c,lowerMiddleRank]; omega
      exact ⟨c-w,by omega,by omega,by rw [Nat.add_sub_of_le (by omega : w ≤ c)]⟩
    · obtain ⟨i,lim,con⟩ := offset (w+b) c (k+2*j+1) (by omega)
      exact ⟨b+i,by omega,by omega,by rwa [← Nat.add_assoc]⟩
  · omega
  · omega

theorem mixed_bound {n s t j k : ℕ} (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (dim : s+2*t+j=n) (width : j < k) :
    score B (middle^s*pair^t*pathPoly j) ≤ score (localResidue n k j) (middle^s*pair^t*pathPoly j) := by
  simpa [binaryPoly,homogeneous] using
    mixed_from (l := s) (u := 0) (e := 0) B sep dim width (by omega) (by omega)

private def term (l s t j : ℕ) : Poly := letters^l*middle^s*pair^t*pathPoly j

private theorem full_bound {n k l s t : ℕ} (eq : l+s+2*t+k=n)
    (B : Finset (Word n)) (sep : KSeparated (B : Set (Word n)) k) :
    score B (term l s t k) ≤ score (lowerResidueFinset n 3 k) (term l s t k) := by
  obtain rfl : n=k+(l+(s+(t+t))) := by omega
  rw [term,← cap_profile]
  simp only [map_sum]
  apply sum_le_sum
  intro v _
  apply sum_le_sum
  intro w _
  rw [← trunc_top]
  exact full_cell B sep (fun x _ ↦ le_top _ _ x) _

/-- The sum of the exact comparison costs of the terminal terms in the
capped four-letter expansion. Scores include a factor of n factorial. -/
def cover (n k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,s,t,j => if j=k then score (lowerResidueFinset n 3 k) (term 0 s t j)
      else score (localResidue n k j) (term 0 s t j)
  | l+1,s,t,j => if j=k then score (lowerResidueFinset n 3 k) (term (l+1) s t j)
      else match j with
        | 0 => cover n k l s t 1
        | j+1 => cover n k l s t (j+2)+cover n k l (s+1) t (j+1)+cover n k l s (t+1) j

/-- The bound can be evaluated using integer coefficients in all dimensions. -/
theorem universal {n k : ℕ} (hk : 0 < k) (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) :
    Fintype.card (Equiv.Perm (Fin n))*B.card ≤ cover n k n 0 0 0 := by
  have go (l s t j : ℕ) (eq : l+s+2*t+j=n) (width : j ≤ k) :
      score B (term l s t j) ≤ cover n k l s t j := by
    induction l generalizing s t j with
    | zero =>
      rw [cover]
      split_ifs with full
      · subst j; exact full_bound eq B sep
      · simpa [term] using mixed_bound B sep (s := s) (t := t) (by omega) (by omega : j < k)
    | succ l ih =>
      cases j with
      | zero =>
        rw [cover,if_neg (by omega : 0 ≠ k)]
        have h := ih s t 1 (by omega) hk
        convert h using 2
        have one : pathPoly 1=letters := by simp [pathPoly,letters,basic,homogeneous]; ring
        simp only [term,one,show pathPoly 0=1 by rfl,pow_succ]; ring
      | succ j =>
        rw [cover]
        split_ifs with full
        · subst k
          exact full_bound (n := n) (k := j+1) (l := l+1) (s := s) (t := t) eq B sep
        ·
          have up := ih s t (j+2) (by omega) (by omega)
          have stay := ih (s+1) t (j+1) (by omega) (by omega)
          have down := ih s (t+1) j (by omega) (by omega)
          have split : letters*pathPoly (j+1)=pathPoly (j+2)+middle*pathPoly (j+1)+pair*pathPoly j :=
            four_letter_split _ _ _ _ j
          have identity : term (l+1) s t (j+1) =
              term l s t (j+2)+term l (s+1) t (j+1)+term l s (t+1) j := by
            unfold term
            calc _ = letters^l*middle^s*pair^t*(letters*pathPoly (j+1)) := by rw [pow_succ]; ring
                 _ = _ := by rw [split,pow_succ middle,pow_succ pair]; ring
          rw [identity,map_add,map_add]
          exact Nat.add_le_add (Nat.add_le_add up stay) down
  have h := go n 0 0 0 (by omega) (by omega)
  simp only [term,pow_zero,mul_one,show pathPoly 0=1 by rfl,← all_words,map_sum,score_mon,Diagonal.sum_orbit] at h
  exact h

end
end WeightedChains.DThree.TwoDiagonals
