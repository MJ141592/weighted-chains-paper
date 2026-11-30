import WeightedChains.DThree.TailMatching
import WeightedChains.DThree.GapCapacity

/-! Matching a band to its top rank by extending the support along a single
Boolean symmetric chain. Iteration determines the optimum in a truncated cube. -/

namespace WeightedChains.SupportBands

open WeightedChains.Cube WeightedChains.LargeK WeightedChains.TailMatching Finset

private def flag {n d : ℕ} (x : Cube n d) : Cube n 1 := fun i ↦ if (x i).val = 0 then 0 else 1

private theorem flag_rank {n d : ℕ} (x : Cube n d) : rank (flag x) ≤ rank x := by
  apply sum_le_sum
  intro i _
  simp only [flag]
  split_ifs with h
  · simp [h]
  · simp; omega

private def extendsWord {n d : ℕ} (x y : Cube n d) : Prop := ∀ i, (x i).val ≠ 0 → y i = x i

private theorem order_of_flags {n d : ℕ} {x y z : Cube n d}
    (hx : extendsWord x z) (hy : extendsWord y z) (h : flag x ≤ flag y) : x ≤ y := by
  intro i
  by_cases e : (x i).val = 0
  · change (x i).val ≤ (y i).val
    omega
  · have ne : (y i).val ≠ 0 := by
      intro f
      have hi := h i
      simp [flag,e,f] at hi
    exact le_of_eq ((hx i e).symm.trans (hy i ne))

private theorem distance_le_between {n d : ℕ} {x y z : Cube n d} (h : x ≤ y) (g : y ≤ z) :
    hammingDistance x y ≤ hammingDistance x z := by
  apply card_le_card
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro eq
  exact (mem_filter.mp hi).2 (le_antisymm (h i) (eq ▸ g i))

private theorem extend {n d k r : ℕ} (hd : 0 < d) (hn : 2*r ≤ n+1) (x : Cube n d)
    (cap : rank x ≤ r) (near : r ≤ rank x+k*d) :
    ∃ y, rank y = r ∧ x ≤ y ∧ hammingDistance x y ≤ k ∧ extendsWord x y ∧
      ((cubeSCD n 1).encode (flag y)).1 = ((cubeSCD n 1).encode (flag x)).1 := by
  classical
  by_cases atTop : rank x = r
  · exact ⟨x,atTop,le_rfl,by simp [hammingDistance,differingCoordinates],
      fun _ _ ↦ rfl,rfl⟩
  let S := cubeSCD n 1
  let h := r-rank x
  let l := min h k
  have hlh : l ≤ h := min_le_left _ _
  have hlk : l ≤ k := min_le_right _ _
  have fill : h ≤ l*d := by
    dsimp [l]
    rcases le_total h k with e | e
    · rw [min_eq_left e]
      exact Nat.le_mul_of_pos_right h hd
    · rw [min_eq_right e]
      dsimp [h]; omega
  have base := flag_rank x
  have st : S.startRank (S.encode (flag x)).1 ≤ rank (flag x) := by
    have := S.rank_encode (flag x)
    omega
  obtain ⟨v,hi,hv,rv⟩ := raise_on_chain S (flag x) (q := rank (flag x)+l) (by omega)
    (by dsimp [h] at hlh; omega)
  let I := univ.filter fun i ↦ flag x i ≠ v i
  have fresh (i) (mem : i ∈ I) : (x i).val = 0 ∧ (v i).val = 1 := by
    have ne := (mem_filter.mp mem).2
    have le := hv i
    have lt := (v i).isLt
    by_cases zero : (x i).val = 0
    · simp only [flag,zero,if_true] at ne
      exact ⟨zero,by have : (v i).val ≠ 0 := fun e ↦ ne (Fin.ext e.symm); omega⟩
    · simp only [flag,zero,if_false] at ne le
      exact False.elim (ne (Fin.ext (by change 1 ≤ (v i).val at le; change 1 = (v i).val; omega)))
  have unchanged (i) (mem : i ∉ I) : flag x i = v i := by simpa [I] using mem
  have diff (i) : (v i).val = (flag x i).val + if i ∈ I then 1 else 0 := by
    by_cases mem : i ∈ I
    · obtain ⟨zero,one⟩ := fresh i mem
      simp [flag,zero,one,mem]
    · simp [unchanged i mem,mem]
  have count : I.card = l := by
    have rr : rank v = rank (flag x) + I.card := by simp [rank,diff,sum_add_distrib]
    omega
  let promoted (a : Fin (d+1)) : Cube n d := fun i ↦ if i ∈ I then a else x i
  have weight (a : Fin (d+1)) : rank (promoted a) = rank x + l*a.val := by
    have point (i) : (promoted a i).val = (x i).val + if i ∈ I then a.val else 0 := by
      by_cases mem : i ∈ I
      · simp [promoted,mem,(fresh i mem).1]
      · simp [promoted,mem]
    simp [rank,point,sum_add_distrib,count]
  let one : Fin (d+1) := ⟨1,by omega⟩
  let top : Fin (d+1) := ⟨d,by omega⟩
  have between : promoted one ≤ promoted top := by
    intro i
    by_cases mem : i ∈ I
    · simp only [promoted,mem,if_true,Fin.le_def]
      exact show 1 ≤ d from hd
    · simp [promoted,mem]
  have low : rank (promoted one) ≤ r := by rw [weight]; dsimp [one,h] at *; omega
  have high : r ≤ rank (promoted top) := by rw [weight]; change r ≤ rank x+l*d; dsimp [h] at fill; omega
  obtain ⟨y,lo,up,ry⟩ := WeightedChains.DThree.exists_at_offset between (r-rank (promoted one)) (by omega)
  have same (i) (mem : i ∉ I) : y i = x i :=
    le_antisymm (by simpa [promoted,mem] using up i) (by simpa [promoted,mem] using lo i)
  have xy : x ≤ y := by
    intro i
    by_cases mem : i ∈ I
    · change (x i).val ≤ (y i).val
      rw [(fresh i mem).1]; exact Nat.zero_le _
    · exact (same i mem).ge
  have flags : flag y = v := by
    funext i
    by_cases mem : i ∈ I
    · have pos : 1 ≤ (y i).val := by simpa [promoted,mem,one,Fin.le_def] using lo i
      simp [flag,show (y i).val ≠ 0 by omega]
      exact Fin.ext (fresh i mem).2.symm
    · simpa only [flag,same i mem] using unchanged i mem
  refine ⟨y,by omega,xy,?_,?_,by simpa [flags] using hi⟩
  · apply le_trans _ (count ▸ hlk)
    apply card_le_card
    intro i mem
    by_contra no
    exact (mem_filter.mp mem).2 (same i no).symm
  · intro i pos
    exact same i (fun mem ↦ pos (fresh i mem).1)

/-- A band of `dk+1` ranks in the initial half of the coordinate count
matches into its highest rank, including the case `2r = n+1`. -/
theorem band_matching {n d k r : ℕ} (hd : 0 < d) (hn : 2*r ≤ n+1)
    (B : Finset (Cube n d)) (sep : KSeparated (B : Set (Cube n d)) k)
    (cap : ∀ x ∈ B, rank x ≤ r) (near : ∀ x ∈ B, r ≤ rank x+k*d) :
    Nonempty (Matching B k r) := by
  classical
  choose f ht ha hdist hext hi using
    fun x : B ↦ extend hd hn x.val (cap _ x.property) (near _ x.property)
  have inj : Function.Injective f := by
    intro x y eq
    have same : ((cubeSCD n 1).encode (flag x.val)).1 = ((cubeSCD n 1).encode (flag y.val)).1 := by
      rw [← hi x,eq,hi]
    apply Subtype.ext
    by_contra ne
    rcases (cubeSCD n 1).comparable_of_same_chain same with h | h
    · have xy := order_of_flags (eq ▸ hext x) (hext y) h
      have dist := distance_le_between xy (ha y)
      rw [← eq] at dist
      exact (hdist x).not_gt ((sep x.property y.property xy ne).trans_le dist)
    · have yx := order_of_flags (eq.symm ▸ hext y) (hext x) h
      have dist := distance_le_between yx (ha x)
      rw [eq] at dist
      exact (hdist y).not_gt ((sep y.property x.property yx (Ne.symm ne)).trans_le dist)
  exact ⟨⟨⟨f,inj⟩,ht,ha,hdist⟩⟩


theorem band_rigidity {n d k r : ℕ} (hd : 0 < d) (hn : 2*r ≤ n)
    (B : Finset (Cube n d)) (sep : KSeparated (B : Set (Cube n d)) k)
    (cap : ∀ x ∈ B, rank x ≤ r) (near : ∀ x ∈ B, r ≤ rank x+k*d) :
    B.card ≤ (boundary n d r).card ∧ (B.card = (boundary n d r).card → B = boundary n d r) := by
  classical
  obtain ⟨M⟩ := band_matching hd (by omega) B sep cap near
  have sub : univ.map M.embed ⊆ boundary n d r := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_map.mp hy
    exact mem_boundary.mpr (M.target x)
  refine ⟨by simpa using card_le_card sub,fun eq ↦ ?_⟩
  have fixing (i : Fin n) : ∃ T : Matching B k r, ∀ x, T.embed x i = x.val i := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      apply of_slices B cap i
      intro a
      apply band_matching hd (by omega)
      · intro u v hu hv huv ne
        have different : i.insertNth a u ≠ i.insertNth a v := fun e ↦ ne (by
          simpa using congrArg (fun w : Cube (m+1) d ↦ i.removeNth w) e)
        simpa only [inserted_dist] using sep (mem_slice.mp hu) (mem_slice.mp hv) (inserted_le i a huv) different
      · intro u hu
        have h := cap _ (mem_slice.mp hu)
        rw [inserted_rank] at h
        omega
      · intro u hu
        have h := near _ (mem_slice.mp hu)
        rw [inserted_rank] at h
        omega
  have loss := rank_deficit_of_fixing (by have := Nat.le_mul_of_pos_right n hd; omega) B cap fixing
  rw [eq] at loss
  have zero : (∑ x ∈ B, (r-rank x)) = 0 := by omega
  apply eq_of_subset_of_card_le _ eq.ge
  intro x hx
  apply mem_boundary.mpr
  have hz := (sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ B) ↦ Nat.zero_le (r-rank x))).mp zero x hx
  have := cap x hx
  omega

/-- Successive boundary ranks, down to rank zero. -/
def truncated (n d k r : ℕ) : Finset (Cube n d) :=
  univ.filter fun x ↦ rank x ≤ r ∧ rank x ≡ r [MOD k*d+1]

/-- The last residue is the unique maximum on the entire truncation up to
`r ≤ n/2`, however many full periods it contains. -/
theorem truncated_rigidity {n d k r : ℕ} (hd : 0 < d) (hn : 2*r ≤ n)
    (B : Finset (Cube n d)) (sep : KSeparated (B : Set (Cube n d)) k) (cap : ∀ x ∈ B, rank x ≤ r) :
    B.card ≤ (truncated n d k r).card ∧ (B.card = (truncated n d k r).card → B = truncated n d k r) := by
  classical
  induction r using Nat.strong_induction_on generalizing B with
  | h r ih =>
    let M := k*d+1
    by_cases short : r < M
    · have target : truncated n d k r = boundary n d r := by
        ext x
        simp only [truncated,mem_filter,mem_univ,true_and,mem_boundary]
        constructor
        · rintro ⟨h,eq⟩
          change rank x % M = r % M at eq
          simpa only [Nat.mod_eq_of_lt (h.trans_lt short),Nat.mod_eq_of_lt short] using eq
        · rintro eq; exact ⟨eq.le,eq ▸ Nat.ModEq.refl _⟩
      rw [target]
      exact band_rigidity hd hn B sep cap (fun _ _ ↦ by dsimp [M] at short; omega)
    · let A := B.filter fun x ↦ r ≤ rank x+k*d
      let D := B.filter fun x ↦ ¬r ≤ rank x+k*d
      have hA := band_rigidity (k := k) hd hn A
        (fun hx hy ↦ sep (mem_filter.mp hx).1 (mem_filter.mp hy).1)
        (fun x hx ↦ cap x (mem_filter.mp hx).1) (fun _ hx ↦ (mem_filter.mp hx).2)
      have pos : 0 < M := by dsimp [M]; omega
      have hD := ih (r-M) (by omega) (by omega) D
        (fun hx hy ↦ sep (mem_filter.mp hx).1 (mem_filter.mp hy).1)
        (fun x hx ↦ by have a := (mem_filter.mp hx).2; dsimp [M]; omega)
      have parts : B = A ∪ D := (filter_union_filter_not_eq _ _).symm
      have dis : Disjoint A D := by exact disjoint_filter_filter_not _ _ _
      have cb : B.card = A.card+D.card := by rw [parts,card_union_of_disjoint dis]
      have rem : r = (r-M)+M := by omega
      have phase : r ≡ r-M [MOD M] := by
        calc r ≡ (r-M)+M [MOD M] := rem ▸ Nat.ModEq.refl _
             _ ≡ r-M [MOD M] := Nat.modEq_iff_dvd.mpr (by push_cast; ring_nf; simp)
      have target : truncated n d k r = boundary n d r ∪ truncated n d k (r-M) := by
        ext x
        simp only [truncated,mem_filter,mem_univ,true_and,mem_union,mem_boundary]
        change (rank x ≤ r ∧ rank x ≡ r [MOD M]) ↔ _
        constructor
        · rintro ⟨h,he⟩
          by_cases ee : rank x = r
          · exact Or.inl ee
          · have hh := Nat.le_of_dvd (by omega : 0 < r-rank x) he.dvd'
            exact Or.inr ⟨by omega,he.trans phase⟩
        · rintro (he | ⟨h,he⟩)
          · exact ⟨he.le,he ▸ Nat.ModEq.refl _⟩
          · exact ⟨by omega,he.trans phase.symm⟩
      have dt : Disjoint (boundary n d r) (truncated n d k (r-M)) := by
        apply disjoint_left.mpr
        intro x hx hy
        have a := mem_boundary.mp hx
        have b := (mem_filter.mp hy).2.1
        omega
      rw [target,card_union_of_disjoint dt]
      refine ⟨by omega,fun eq ↦ ?_⟩
      have ea := hA.2 (by omega)
      have ed := hD.2 (by omega)
      rw [parts,ea,ed]

end WeightedChains.SupportBands
