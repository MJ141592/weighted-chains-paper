import WeightedChains.DThree.FiveStabilityCore

/-! The normalized-rank contraction for a core block and multiplication of
the uncovered fractions for blocks of different sizes. -/

namespace WeightedChains.DThree.FiveStability

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Diagonal Finset
noncomputable section

private theorem best_prefix {k : ℕ} (g : Word k → ℝ) (x : Word k) :
    ∃ P : Finset (Word k), IntervalPath ⊥ x P ∧
      ∀ Q : Finset (Word k), IntervalPath ⊥ x Q → ∑ z ∈ Q, g z ≤ ∑ z ∈ P, g z := by
  classical
  let choices := univ.filter fun P : Finset (Word k) ↦ IntervalPath ⊥ x P
  obtain ⟨Q,hQ⟩ := interval_path (⊥ : Word k) x bot_le
  obtain ⟨P,hP,best⟩ := exists_max_image choices (fun T ↦ ∑ z ∈ T, g z)
    ⟨Q,mem_filter.mpr ⟨mem_univ _,hQ⟩⟩
  exact ⟨P,(mem_filter.mp hP).2,fun T ht ↦ best T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

private theorem extend_prefix {k : ℕ} {x y : Word k} {P : Finset (Word k)}
    (hP : IntervalPath ⊥ x P) (le : x ≤ y) (step : rank y = rank x + 1) :
    IntervalPath ⊥ y (insert y P) := by
  constructor
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨bot_le,le_rfl⟩
    · exact ⟨bot_le,(hP.bounds z hz).2.trans le⟩
  · intro v hv z hz
    rcases mem_insert.mp hv with ev | hpv <;> rcases mem_insert.mp hz with ez | hpz
    · rw [ev,ez]; exact Or.inl le_rfl
    · rw [ev]; exact Or.inr ((hP.bounds _ hpz).2.trans le)
    · rw [ez]; exact Or.inl ((hP.bounds _ hpv).2.trans le)
    · exact hP.chain _ hpv _ hpz
  · intro s hs hsy
    by_cases e : s = rank y
    · exact ⟨y,mem_insert_self ..,e.symm⟩
    · obtain ⟨z,hz,rz⟩ := hP.ranks s hs (by omega)
      exact ⟨z,mem_insert_of_mem hz,rz⟩

/-- The rank-uniform average of the full-path inequalities. The maximum
prefix path sum is a potential for the adjacent-rank comparison. -/
theorem normalized_rank_dual {k : ℕ} (g : Word k → ℝ) (hg : Admissible k g) :
    ∑ x, (1 / size k (rank x)) * g x ≤ 0 := by
  classical
  let path (x : Word k) := (best_prefix g x).choose
  let value (x : Word k) := ∑ z ∈ path x, g z
  have valid (x : Word k) : IntervalPath ⊥ x (path x) := (best_prefix g x).choose_spec.1
  have best (x : Word k) (Q : Finset (Word k)) (hQ : IntervalPath ⊥ x Q) :
      ∑ z ∈ Q, g z ≤ value x := (best_prefix g x).choose_spec.2 Q hQ
  have rb : rank (⊥ : Word k) = 0 := sum_eq_zero fun _ _ ↦ rfl
  have rt : rank (⊤ : Word k) = 3*k := by simp [rank,Pi.top_apply,Nat.mul_comm]
  have start : avg 0 g ≤ avg 0 value := by
    apply avg_mono
    intro x hx
    have e : (⊥ : Word k) = x := by
      by_contra ne
      have lt := rank_strictMono (bot_le : (⊥ : Word k) ≤ x) ne
      omega
    subst x
    have one : IntervalPath (⊥ : Word k) ⊥ {⊥} := by constructor <;> simp_all
    simpa using best ⊥ {⊥} one
  have step (j : ℕ) (hj : j < 3*k) :
      avg j value ≤ avg ((j:ℤ)+1) value - avg ((j:ℤ)+1) g := by
    have h := avg_adjacent k j value (fun y ↦ value y - g y)
      (size_pos (by omega)) (by exact_mod_cast size_pos (n := k) (r := j+1) (by omega)) (by
        intro x y rx ry hxy
        have next : rank y = rank x + 1 := by omega
        have notMem : y ∉ path x := by
          intro hy
          have := rank_mono ((valid x).bounds y hy).2
          omega
        have h := best y (insert y (path x)) (extend_prefix (valid x) hxy next)
        rw [sum_insert notMem] at h
        change g y + value x ≤ value y at h
        linarith)
    have sub : avg ((j:ℤ)+1) (fun y ↦ value y - g y) =
        avg ((j:ℤ)+1) value - avg ((j:ℤ)+1) g := by
      unfold avg total
      rw [← sub_div,← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp
    rwa [sub] at h
  have along (j : ℕ) (hj : j ≤ 3*k) : ∑ t ∈ range (j+1), avg (t:ℤ) g ≤ avg (j:ℤ) value := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith [ih (by omega),step j (by omega)]
  have finish : avg ((3*k:ℕ):ℤ) value ≤ 0 := by
    have upper := avg_mono (r := ((3*k:ℕ):ℤ)) (f := value) (g := fun _ ↦ 0) (by
      intro x hx
      have eq : x = (⊤ : Word k) := by
        by_contra ne
        have := rank_strictMono (le_top : x ≤ (⊤ : Word k)) ne
        omega
      subst x
      exact hg _ (valid ⊤).full_test)
    simpa [avg,total] using upper
  have expand (j : ℕ) : avg j g =
      ∑ x, if rank x = j then (1 / size k (rank x)) * g x else 0 := by
    unfold avg total
    rw [sum_div]
    apply sum_congr rfl
    intro x _
    by_cases e : rank x = j
    · simp [e,div_eq_mul_inv,mul_comm]
    · simp [e]
  have h := (along (3*k) le_rfl).trans finish
  simp_rw [expand] at h
  rw [sum_comm] at h
  simpa [sum_ite_eq,show ∀ x : Word k, rank x < 3*k+1 from fun x ↦ by have := rank_le x; omega] using h

/-- The five-coordinate block has uncovered fraction at most 154/155. -/
def fiveBlock : FractionalBlock 5 5 (154/155 : ℝ) where
  coverage x := 1 / size 5 (rank x)
  lower x := by
    have h := one_div_le_one_div_of_le (size_pos_of_word x) (five_peak x)
    norm_num at h ⊢
    exact h
  upper x := by
    apply (div_le_one (size_pos_of_word x)).mpr
    rw [card_size]
    exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr ⟨x,mem_rankLayer.mpr rfl⟩)
  dual := normalized_rank_dual

/-- One block multiplies an existing contraction on the remaining digits. -/
theorem prepend_block {k b n : ℕ} {q e : ℝ} (C : FractionalBlock k b q) (he : 0 ≤ e)
    (tail : Contracts k n e) : Contracts k (b+n) (q*e) := by
  let F := standard b n
  intro g hg
  let G (x : Word b) := ∑ y, g (F.equiv (x,y))
  let P (x : Word b) := ∑ y, max (g (F.equiv (x,y))) 0
  have hn : ∑ u, C.coverage u * G u ≤ 0 := by
    dsimp [G]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_nonpos
    intro v _
    apply C.dual
    intro T hT
    simpa only [sum_map,Blocks.left_apply] using hg _ (F.left_test v hT)
  have rem (x : Word b) : (1 - C.coverage x)*G x ≤ q*e*P x := by
    calc
      _ ≤ (1-C.coverage x)*(e*P x) :=
        mul_le_mul_of_nonneg_left (tail _ (hg.slice F x)) (sub_nonneg.mpr (C.upper x))
      _ ≤ q*(e*P x) := mul_le_mul_of_nonneg_right (by linarith [C.lower x])
        (mul_nonneg he (sum_nonneg (fun _ _ ↦ le_max_right _ _)))
      _ = _ := by ring
  have split (x : Word b) : G x = C.coverage x*G x + (1-C.coverage x)*G x := by ring
  rw [F.sum_eq,show (∑ x, ∑ y, g (F.equiv (x,y))) = ∑ x, G x from rfl,
    sum_congr rfl (fun x _ ↦ split x),sum_add_distrib,
    F.sum_eq (fun x ↦ max (g x) 0),mul_sum]
  exact (add_le_of_nonpos_left hn).trans (sum_le_sum fun x _ ↦ rem x)

theorem prepend_blocks {k b n : ℕ} {q e : ℝ} (C : FractionalBlock k b q) (he : 0 ≤ e)
    (tail : Contracts k n e) (s : ℕ) : Contracts k (b*s+n) (q^s*e) := by
  have hq : 0 ≤ q := by linarith [C.lower 0,C.upper 0]
  induction s with
  | zero => simpa using tail
  | succ s ih =>
    convert prepend_block C (mul_nonneg (pow_nonneg hq s) he) ih using 1
    · ring
    · rw [pow_succ]; ring

/-- Uncovered fraction from maximal disjoint blocks of sizes 99, 30 and 5. -/
def tailError (m : ℕ) : ℝ :=
  (1/4400 : ℝ)^(m/99) * ((19/100 : ℝ)^((m%99)/30) * (154/155 : ℝ)^(((m%99)%30)/5))

theorem tail_contracts (C : FractionalBlock 5 99 (1/4400 : ℝ))
    (D : FractionalBlock 5 30 (19/100 : ℝ)) (m : ℕ) : Contracts 5 m (tailError m) := by
  let t := m%99
  let v := t%30
  have small := fiveBlock.contracts (v/5) (n := v) (Nat.mul_div_le v 5)
  have left := prepend_blocks D (by positivity : (0:ℝ) ≤ (154/155)^(v/5)) small (t/30)
  have both := prepend_blocks C (by positivity : (0:ℝ) ≤ (19/100)^(t/30) * (154/155)^(v/5)) left (m/99)
  have eq : 99*(m/99)+(30*(t/30)+v) = m := by dsimp [t,v]; omega
  rw [eq] at both
  exact both

private theorem decay {s t : ℕ} (hs : 2 ≤ s) (ht : t < 99) :
    155 * 186 * (3*(99*(s:ℝ)+t+1)+4) *
      ((1/4400 : ℝ)^s * ((19/100 : ℝ)^(t/30) * (154/155 : ℝ)^((t%30)/5))) < 1 := by
  induction s, hs using Nat.le_induction with
  | base =>
    by_cases first : t < 30
    · interval_cases t <;> norm_num
    · have pos : 1 ≤ t/30 := by omega
      have rate : (19/100 : ℝ)^(t/30) * (154/155 : ℝ)^((t%30)/5) ≤ 19/100 := by
        calc
          _ ≤ (19/100 : ℝ)^1 * 1 := mul_le_mul
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) pos)
            (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by positivity)
          _ = _ := by norm_num
      have ht' : (t:ℝ) ≤ 98 := by exact_mod_cast (show t ≤ 98 by omega)
      calc
        _ ≤ 155 * 186 * (3*(99*(2:ℝ)+98+1)+4) * ((1/4400:ℝ)^2 * (19/100)) := by gcongr; norm_num
        _ < 1 := by norm_num
  | succ s hs ih =>
    have h : (3*(99*((s:ℝ)+1)+t+1)+4)*(1/4400) ≤ 3*(99*(s:ℝ)+t+1)+4 := by
      have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith [Nat.cast_nonneg (α := ℝ) t]
    rw [Nat.cast_succ,pow_succ]
    calc
      _ = 155 * 186 * ((3*(99*((s:ℝ)+1)+t+1)+4)*(1/4400)) *
          ((1/4400:ℝ)^s * ((19/100:ℝ)^(t/30)*(154/155:ℝ)^((t%30)/5))) := by ring
      _ ≤ 155 * 186 * (3*(99*(s:ℝ)+t+1)+4) *
          ((1/4400:ℝ)^s * ((19/100:ℝ)^(t/30)*(154/155:ℝ)^((t%30)/5))) := by gcongr
      _ < 1 := ih

theorem tail_small {m : ℕ} (hm : 198 ≤ m) : 155 * (3*((m:ℝ)+1)+4) * tailError m < 1/186 := by
  have h := decay (s := m/99) (t := m%99) (by omega) (by omega)
  have div : 99 * ((m/99:ℕ):ℝ) + (m%99:ℕ) = m := by
    exact_mod_cast (show 99*(m/99)+m%99 = m by omega)
  rw [div] at h
  unfold tailError
  linarith

/-- The full cardinality and equality conclusion in every dimension from 204,
given the two packing blocks and the local six-coordinate recognition gap. -/
theorem five_tail_of_box (C : FractionalBlock 5 99 (1/4400 : ℝ))
    (D : FractionalBlock 5 30 (19/100 : ℝ)) (R : BoxRecognition 5 (1/186 : ℝ))
    {n : ℕ} (hn : 204 ≤ n) (B : Finset (Word n)) (hB : KSeparated (B : Set (Word n)) 5) :
    B.card ≤ (lowerResidueFinset n 3 5).card ∧
      (B.card = (lowerResidueFinset n 3 5).card ↔
        B = lowerResidueFinset n 3 5 ∨ B = upperResidueFinset n 3 5) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = 5+(m+1) := ⟨n-6,by omega⟩
  apply cardinality_and_uniqueness_of_residues (by norm_num) (by omega) B
  exact eq_residue_of_box R (by norm_num) (by norm_num : (0:ℝ) ≤ 155)
    (by unfold tailError; positivity) (tail_contracts C D m) (tail_small (by omega))
    B hB (five_width B hB)

end
end WeightedChains.DThree.FiveStability
