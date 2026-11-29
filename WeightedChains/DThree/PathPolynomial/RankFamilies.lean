import WeightedChains.DThree.Diagonal.Band
import WeightedChains.DThree.Eventual.Main

/-! Compression of separated sets of whole ranks towards one residue. -/

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Diagonal Finset
noncomputable section

/-- Snap each occupied rank towards the centre. The interval of permissible
phases is bounded by the two innermost selected ranks on opposite sides. -/
theorem round_ranks (S : Finset ℤ) (c M : ℤ) (hM : 0 < M)
    (gap : ∀ p ∈ S, ∀ t ∈ S, p < t → p+M ≤ t) :
    ∃ q : ℤ, ∃ F : ℤ → ℤ, Set.InjOn F S ∧ ∀ p ∈ S,
      F p ≡ q [ZMOD M] ∧
        (p ≤ c → p ≤ F p ∧ F p ≤ c) ∧ (c < p → c < F p ∧ F p ≤ p) := by
  let T := insert (c+1-M) (S.filter (· ≤ c))
  have hT : T.Nonempty := ⟨_,mem_insert_self ..⟩
  let q := T.max' hT
  have hq := T.max'_mem hT
  have anchor : c+1-M ≤ q := le_max' _ _ (mem_insert_self ..)
  have hq_le : q ≤ c := by
    rcases mem_insert.mp hq with h | h
    · dsimp [q] at *; omega
    · exact (mem_filter.mp h).2
  have left (p) (hp : p ∈ S) (h : p ≤ c) : p ≤ q :=
    le_max' _ _ (mem_insert_of_mem <| mem_filter.mpr ⟨hp,h⟩)
  have right (p) (hp : p ∈ S) (h : c < p) : q+M ≤ p := by
    change _ ∈ insert _ _ at hq
    rcases mem_insert.mp hq with h' | h'
    · change q = c+1-M at h'; omega
    · exact gap q (mem_filter.mp h').1 p hp (by omega)
  let F (p : ℤ) := if p ≤ c then p+(q-p)%M else p-(p-q-M)%M
  have bounds (p) (hp : p ∈ S) :
      (p ≤ c → p ≤ F p ∧ F p ≤ c ∧ F p < p+M) ∧
      (c < p → c < F p ∧ F p ≤ p ∧ p-M < F p) := by
    constructor
    · intro h
      have h₁ := Int.emod_nonneg (q-p) hM.ne'
      have h₂ := Int.emod_lt_of_pos (q-p) hM
      have h₃ := Int.emod_add_mul_ediv (q-p) M
      have h₄ := mul_nonneg hM.le (Int.ediv_nonneg (sub_nonneg.mpr (left p hp h)) hM.le)
      simp only [F,if_pos h]; omega
    · intro h
      have h₁ := Int.emod_nonneg (p-q-M) hM.ne'
      have h₂ := Int.emod_lt_of_pos (p-q-M) hM
      have h₃ := Int.emod_add_mul_ediv (p-q-M) M
      have h₄ := mul_nonneg hM.le (Int.ediv_nonneg (by linarith [right p hp h] : 0 ≤ p-q-M) hM.le)
      simp only [F,if_neg (not_le.mpr h)]; omega
  have strict (p t) (hp : p ∈ S) (ht : t ∈ S) (h : p < t) : F p < F t := by
    have hg := gap p hp t ht h
    rcases le_or_gt t c with tlo | thi
    · have ep := (bounds p hp).1 (by omega)
      have et := (bounds t ht).1 tlo
      omega
    · have et := (bounds t ht).2 thi
      rcases le_or_gt p c with plo | phi
      · have ep := (bounds p hp).1 plo; omega
      · have ep := (bounds p hp).2 phi; omega
  refine ⟨q,F,fun p hp t ht he ↦ ?_,?_⟩
  · rcases lt_trichotomy p t with h | h | h
    · exact ((strict p t hp ht h).ne he).elim
    · exact h
    · exact ((strict t p ht hp h).ne he.symm).elim
  · intro p hp
    refine ⟨?_,fun h ↦ ⟨((bounds p hp).1 h).1, ((bounds p hp).1 h).2.1⟩,
      fun h ↦ ⟨((bounds p hp).2 h).1,((bounds p hp).2 h).2.1⟩⟩
    apply Int.modEq_iff_dvd.mpr
    dsimp only [F]
    split
    · refine ⟨(q-p)/M,?_⟩
      linarith [Int.emod_add_mul_ediv (q-p) M]
    · refine ⟨-((p-q-M)/M)-1,?_⟩
      linarith [Int.emod_add_mul_ediv (p-q-M) M]

private theorem full_rank_path (n : ℕ) : ∃ P : Finset (Cube n 3),
    Test n P ∧ ∀ s ≤ 3*n, ∃ x ∈ P, rank x = s := by
  obtain ⟨P,hP⟩ := interval_path (⊥ : Cube n 3) ⊤ bot_le
  refine ⟨P, hP.full_test, fun s hs ↦ hP.ranks s ?_ ?_⟩
  · have hb : rank (⊥ : Cube n 3) = 0 := sum_eq_zero fun _ _ ↦ rfl
    omega
  · simpa [rank,Pi.top_apply,Nat.mul_comm] using hs

private theorem gap_of_whole_ranks {n k : ℕ} (hk : k ≤ n)
    (B : Finset (Cube n 3)) (sep : KSeparated (B : Set (Cube n 3)) k)
    (whole : ∀ x ∈ B, ∀ y, rank x = rank y → y ∈ B)
    {x y : Cube n 3} (hx : x ∈ B) (hy : y ∈ B) (lt : rank x < rank y) :
    rank x + (3*k+1) ≤ rank y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  by_contra! close
  let s := min (rank x) (3*m)
  have hmax := rank_le y
  obtain ⟨Q,_,hQ⟩ := full_rank_path m
  obtain ⟨z,_,hz⟩ := hQ s (min_le_right ..)
  obtain ⟨P,hP,hR⟩ := full_rank_path k
  obtain ⟨u,hu,hur⟩ := hR (rank x-s) (by dsimp [s]; omega)
  obtain ⟨v,hv,hvr⟩ := hR (rank y-s) (by dsimp [s]; omega)
  let F := standard k m
  have hs : s ≤ rank x := min_le_left ..
  have rx : rank (F.equiv (u,z)) = rank x := by rw [F.rank_eq,hur,hz]; omega
  have ry : rank (F.equiv (v,z)) = rank y := by rw [F.rank_eq,hvr,hz]; omega
  obtain ⟨hh,hd⟩ := hP.2 u hu v hv
  have huv : u ≤ v := hh.resolve_right (fun h ↦ by have := rank_mono h; omega)
  have hne : F.equiv (u,z) ≠ F.equiv (v,z) := fun e ↦ lt.ne (rx.symm.trans ((congrArg rank e).trans ry))
  have far := sep (whole x hx _ rx.symm) (whole y hy _ ry.symm) ((F.le_iff ..).mpr ⟨huv,le_rfl⟩) hne
  rw [F.dist_eq,dist_self, Nat.add_zero] at far
  omega

private theorem layer_sum (n : ℕ) (S : Finset ℤ) :
    ∑ p ∈ S, size n p =
      ((univ : Finset (Cube n 3)).filter (fun x ↦ (rank x : ℤ) ∈ S)).card := by
  simp only [size,total]
  rw [sum_comm,card_filter]
  push_cast
  simp

private theorem strictly_increasing (n : ℕ) (hn : 2 ≤ n) :
    StrictMonoOn (size n) (Set.Icc (0:ℤ) (3*(n:ℤ)/2)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro p hp t ht h
    have hp' : 0 ≤ p ∧ p ≤ 3 := hp
    have ht' : 0 ≤ t ∧ t ≤ 3 := ht
    obtain ⟨_,_⟩ := hp'
    obtain ⟨_,_⟩ := ht'
    interval_cases p <;> interval_cases t <;> first | omega | norm_num [size_step,size_zero]
  | succ n hn ih =>
    apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
    intro r _ hr hs
    have h₁ := hr.1
    have h₂ : r+1 ≤ 3*((n+1:ℕ):ℤ)/2 := hs.2
    have diff : size n (r-3) < size n (r+1) := by
      by_cases h : r-3 < 0
      · have zero : size n (r-3) = 0 := by
          unfold size total
          apply sum_eq_zero
          intro x _
          rw [if_neg (show (rank x : ℤ) ≠ r-3 by omega)]
        rw [zero]
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ r+1)]
        apply size_pos
        omega
      · by_cases left : r+1 ≤ 3*(n:ℤ)/2
        · exact ih ⟨by omega,by omega⟩ ⟨by omega,left⟩ (by omega)
        · rw [← size_symm n (r+1)]
          exact ih ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
    change size (n+1) r < size (n+1) (r+1)
    simp only [size_step,add_sub_cancel_right,show r+1-2=r-1 by omega,show r+1-3=r-2 by omega]
    linarith

/-- For any separation, a union of whole ranks is bounded by the central
residue. Thus a strict counterexample must contain a partially occupied rank. -/
theorem cardinality_and_uniqueness_of_whole_ranks {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (B : Finset (Cube n 3)) (sep : KSeparated (B : Set (Cube n 3)) k)
    (whole : ∀ x ∈ B, ∀ y, rank x = rank y → y ∈ B) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  apply cardinality_and_uniqueness_of_residues hk (by omega) B
  intro competitive
  let S := B.image (fun x ↦ (rank x : ℤ))
  let M : ℤ := 3*(k:ℤ)+1
  let c : ℤ := (3*(n:ℤ))/2
  have gap (p) (hp : p ∈ S) (t) (ht : t ∈ S) (h : p < t) : p+M ≤ t := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    have hn : rank x + (3*k+1) ≤ rank y := gap_of_whole_ranks hkn B sep whole hx hy (by exact_mod_cast h)
    dsimp [M]; exact_mod_cast hn
  obtain ⟨q,F,inj,hF⟩ := round_ranks S c M (by dsimp [M]; omega) gap
  have up := strictly_increasing n (by omega)
  have equal (p) (hp : p ∈ S) (ne : p ≠ F p) : size n p < size n (F p) := by
    have range : 0 ≤ p ∧ p ≤ 3*(n:ℤ) := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      have := rank_le x
      omega
    rcases le_or_gt p c with h | h
    · obtain ⟨le,hi⟩ := (hF _ hp).2.1 h
      exact up ⟨range.1,h⟩ ⟨by omega,hi⟩ (lt_of_le_of_ne le ne)
    · obtain ⟨lo,le⟩ := (hF _ hp).2.2 h
      rw [← size_symm n p, ← size_symm n (F p)]
      dsimp [c] at lo h
      exact up ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
  have hh (p) (hp : p ∈ S) : size n p ≤ size n (F p) := by
    by_cases h : p = F p
    · exact le_of_eq (congrArg _ h)
    · exact (equal p hp h).le
  have sub : ((univ : Finset (Cube n 3)).filter (fun x ↦ (rank x : ℤ) ∈ S.image F)) ⊆
      family n k (q : Phase k) := by
    intro x hx
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hx).2
    apply mem_family.mpr
    have hm := (hF _ hp).1
    rw [he] at hm
    have hc := (ZMod.intCast_eq_intCast_iff ..).mpr hm
    simpa only [phase,Int.cast_natCast] using hc
  have hb : ((univ : Finset (Cube n 3)).filter (fun x ↦ (rank x : ℤ) ∈ S)) = B := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact whole _ hy _ (by exact_mod_cast he)
    · exact fun hx ↦ mem_image_of_mem _ hx
  have eqsum : (∑ p ∈ S, size n p) = ∑ p ∈ S, size n (F p) := by
    apply le_antisymm (sum_le_sum hh)
    calc
      _ = ∑ p ∈ S.image F, size n p := (sum_image (fun x hx y hy h ↦ inj hx hy h)).symm
      _ ≤ ((family n k (q : Phase k)).card : ℝ) := by rw [layer_sum]; exact_mod_cast card_le_card sub
      _ ≤ (B.card : ℝ) := by exact_mod_cast competitive (q : Phase k)
      _ = _ := by rw [layer_sum,hb]
  have fixed (p) (hp : p ∈ S) : p = F p := by
    by_contra h
    exact (equal p hp h).ne ((sum_eq_sum_iff_of_le hh).mp eqsum p hp)
  refine ⟨q,eq_of_subset_of_card_le ?_ (competitive _)⟩
  intro x hx
  have hp : (rank x : ℤ) ∈ S := mem_image_of_mem _ hx
  exact sub (mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨_,hp,(fixed _ hp).symm⟩⟩)

end
end WeightedChains.DThree.PathPolynomial
