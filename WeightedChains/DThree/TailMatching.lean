import WeightedChains.Appendices.LargeK

/-! A matching from a separated family in a truncated cube to its boundary.
Two symmetric chains determine which coordinate block to increase. -/

namespace WeightedChains.TailMatching

open WeightedChains.Cube WeightedChains.LargeK Finset

/-- A labelled injection that raises at most `k` digits to reach rank `r`. -/
structure Matching {n d : ℕ} (B : Finset (Cube n d)) (k r : ℕ) where
  embed : B ↪ Cube n d
  target : ∀ x, rank (embed x) = r
  above : ∀ x, x.val ≤ embed x
  distance : ∀ x, hammingDistance x.val (embed x) ≤ k

theorem raise_on_chain {P : Type*} [LE P] {ρ : P → ℕ} {N : ℕ}
    (S : RankedSCD P ρ N) (x : P) {q : ℕ} (lower : ρ x ≤ q)
    (upper : q + S.startRank (S.encode x).1 ≤ N) :
    ∃ y, (S.encode y).1 = (S.encode x).1 ∧ x ≤ y ∧ ρ y = q := by
  obtain ⟨⟨i,p⟩, rfl⟩ := S.encode.symm.surjective x
  simp only [Equiv.apply_symm_apply, S.rank_symm_mk] at lower upper ⊢
  let t : Fin (S.steps i + 1) := ⟨q - S.startRank i, by have := S.symmetric i; omega⟩
  refine ⟨S.encode.symm ⟨i,t⟩, by simp, S.mono_vertex i ?_, ?_⟩
  · change p.val ≤ q - S.startRank i
    omega
  · rw [S.rank_symm_mk]
    dsimp [t]
    omega

private theorem two_blocks {d k r : ℕ} (B : Finset (Cube (k+k) d))
    (sep : KSeparated (B : Set (Cube (k+k) d)) k) (cap : ∀ x ∈ B, rank x ≤ r) (hr : r ≤ k*d) :
    Nonempty (Matching B k r) := by
  classical
  let E := splitCubeEquiv k k d
  let S := cubeSCD k d
  let left (x : Cube (k+k) d) := (E x).1
  let right (x : Cube (k+k) d) := (E x).2
  let idx (u : Cube k d) := (S.encode u).1
  let keepLeft (x : Cube (k+k) d) := S.startRank (idx (right x)) ≤ S.startRank (idx (left x))
  have parts (x : Cube (k+k) d) : rank x = rank (left x) + rank (right x) :=
    rank_splitCubeEquiv k k d x
  have start (u : Cube k d) : S.startRank (idx u) ≤ rank u := by
    have h := S.rank_encode u
    dsimp [idx]
    omega
  have build (x : B) : ∃ y : Cube (k+k) d,
      rank y = r ∧ x.val ≤ y ∧ idx (left y) = idx (left x.val) ∧
      idx (right y) = idx (right x.val) ∧
      (if keepLeft x.val then left y = left x.val else right y = right x.val) := by
    have hx := cap x.val x.property
    rw [parts] at hx
    by_cases h : keepLeft x.val
    · have e : S.startRank (idx (right x.val)) ≤ S.startRank (idx (left x.val)) := h
      obtain ⟨v,hi,hv,hrv⟩ := raise_on_chain S (right x.val) (q := r - rank (left x.val))
        (by omega) (by change _ + S.startRank (idx _) ≤ _; have := start (left x.val); omega)
      let y := E.symm (left x.val, v)
      have hl : left y = left x.val := by simp [left,y]
      have hh : right y = v := by simp [right,y]
      refine ⟨y, by rw [parts,hl,hh,hrv]; omega, ?_, by rw [hl], by simpa [hh,idx] using hi, ?_⟩
      · apply (splitCubeEquiv_le_iff k k d _ _).mp
        exact show (E x.val).1 ≤ (E y).1 ∧ (E x.val).2 ≤ (E y).2 from
          ⟨hl.ge, show right x.val ≤ right y by rwa [hh]⟩
      · simpa [h] using hl
    · have e : S.startRank (idx (left x.val)) ≤ S.startRank (idx (right x.val)) :=
        Nat.le_of_lt (Nat.lt_of_not_ge h)
      obtain ⟨u,hi,hu,hru⟩ := raise_on_chain S (left x.val) (q := r - rank (right x.val))
        (by omega) (by change _ + S.startRank (idx _) ≤ _; have := start (right x.val); omega)
      let y := E.symm (u, right x.val)
      have hl : left y = u := by simp [left,y]
      have hh : right y = right x.val := by simp [right,y]
      refine ⟨y, by rw [parts,hl,hh,hru]; omega, ?_, by simpa [hl,idx] using hi, by rw [hh], ?_⟩
      · apply (splitCubeEquiv_le_iff k k d _ _).mp
        exact show (E x.val).1 ≤ (E y).1 ∧ (E x.val).2 ≤ (E y).2 from
          ⟨show left x.val ≤ left y by rwa [hl], hh.ge⟩
      · simpa [h] using hh
  choose f ht ha hli hri hkeep using build
  have unique (x y : B) (hc : x.val ≤ y.val ∨ y.val ≤ x.val)
      (hd : hammingDistance x.val y.val ≤ k) : x = y := by
    apply Subtype.ext
    by_contra hne
    rcases hc with h | h
    · exact hd.not_gt (sep x.property y.property h hne)
    · rw [hammingDistance_comm] at hd
      exact hd.not_gt (sep y.property x.property h (Ne.symm hne))
  have inj : Function.Injective f := by
    intro x y eq
    have l : idx (left x.val) = idx (left y.val) := by rw [← hli x,eq,hli]
    have g : idx (right x.val) = idx (right y.val) := by rw [← hri x,eq,hri]
    have same : keepLeft x.val ↔ keepLeft y.val := by simp only [keepLeft,l,g]
    have px := hkeep x
    have py := hkeep y
    by_cases h : keepLeft x.val
    · simp only [h,same.mp h,if_true] at px py
      have fixed : left x.val = left y.val := px.symm.trans (eq ▸ py)
      apply unique x y _ (hammingDistance_le_right_of_left_eq k k d fixed)
      rcases S.comparable_of_same_chain g with hg | hg
      · exact Or.inl ((splitCubeEquiv_le_iff k k d _ _).mp ⟨fixed.le,hg⟩)
      · exact Or.inr ((splitCubeEquiv_le_iff k k d _ _).mp ⟨fixed.ge,hg⟩)
    · simp only [h,mt same.mpr h,if_false] at px py
      have fixed : right x.val = right y.val := px.symm.trans (eq ▸ py)
      apply unique x y _ (hammingDistance_le_left_of_right_eq k k d fixed)
      rcases S.comparable_of_same_chain l with hl | hl
      · exact Or.inl ((splitCubeEquiv_le_iff k k d _ _).mp ⟨hl,fixed.le⟩)
      · exact Or.inr ((splitCubeEquiv_le_iff k k d _ _).mp ⟨hl,fixed.ge⟩)
  refine ⟨⟨⟨f,inj⟩,ht,ha,fun x ↦ ?_⟩⟩
  have hp := hkeep x
  split_ifs at hp
  · exact hammingDistance_le_right_of_left_eq k k d hp.symm
  · exact hammingDistance_le_left_of_right_eq k k d hp.symm


theorem inserted_rank {m d : ℕ} (i : Fin (m+1)) (a : Fin (d+1)) (u : Cube m d) :
    rank (i.insertNth (α := fun _ ↦ Fin (d+1)) a u) = a.val + rank u := by
  unfold rank
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem inserted_le {m d : ℕ} (i : Fin (m+1)) (a : Fin (d+1)) {u v : Cube m d}
    (h : u ≤ v) : i.insertNth (α := fun _ ↦ Fin (d+1)) a u ≤ i.insertNth a v := by
  intro j
  exact Fin.succAboveCases i (by simp) (fun t ↦ by simpa using h t) j

theorem inserted_dist {m d : ℕ} (i : Fin (m+1)) (a : Fin (d+1)) (u v : Cube m d) :
    hammingDistance (i.insertNth (α := fun _ ↦ Fin (d+1)) a u) (i.insertNth a v) =
      hammingDistance u v := by
  simp only [hammingDistance,differingCoordinates,card_filter]
  rw [Fin.sum_univ_succAbove _ i]
  simp

/-- The fibre obtained by fixing a specified digit. -/
def slice {m d : ℕ} (B : Finset (Cube (m+1) d)) (i : Fin (m+1)) (a : Fin (d+1)) :
    Finset (Cube m d) :=
  univ.filter fun u ↦ i.insertNth (α := fun _ ↦ Fin (d+1)) a u ∈ B

@[simp] theorem mem_slice {m d : ℕ} {B : Finset (Cube (m+1) d)} {i : Fin (m+1)}
    {a : Fin (d+1)} {u : Cube m d} :
    u ∈ slice B i a ↔ i.insertNth (α := fun _ ↦ Fin (d+1)) a u ∈ B := by simp [slice]

/-- Match each fibre separately to obtain a matching preserving one digit. -/
theorem of_slices {m d k r : ℕ} (B : Finset (Cube (m+1) d)) (cap : ∀ x ∈ B, rank x ≤ r)
    (i : Fin (m+1)) (smaller : ∀ a, Nonempty (Matching (slice B i a) k (r-a.val))) :
    ∃ M : Matching B k r, ∀ x, M.embed x i = x.val i := by
  classical
  let M (a) := (smaller a).some
  let parts (x : B) : Σ a, slice B i a :=
    ⟨x.val i, i.removeNth x.val, mem_slice.mpr (by simp)⟩
  let glue (z : Σ a, slice B i a) : Cube (m+1) d := i.insertNth z.1 ((M z.1).embed z.2)
  have glue_inj : Function.Injective glue := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have hh := (Fin.insertNthEquiv (fun _ : Fin (m+1) ↦ Fin (d+1)) i).injective
      (a₁ := (a,(M a).embed u)) (a₂ := (b,(M b).embed v)) h
    obtain rfl : a = b := congrArg Prod.fst hh
    have uv : u = v := (M a).embed.injective (congrArg Prod.snd hh)
    cases uv
    rfl
  have parts_inj : Function.Injective parts := by
    intro x y h
    have hh := congrArg (fun z : Σ a, slice B i a ↦ i.insertNth (α := fun _ ↦ Fin (d+1)) z.1 z.2.val) h
    apply Subtype.ext
    simpa [parts] using hh
  let f : B ↪ Cube (m+1) d := ⟨glue ∘ parts,glue_inj.comp parts_inj⟩
  have back (x : B) : i.insertNth (x.val i) (parts x).2.val = x.val := by simp [parts]
  refine ⟨⟨f,?_,?_,?_⟩,fun x ↦ by simp [f,glue,parts]⟩
  · intro x
    change rank (i.insertNth (x.val i) ((M (x.val i)).embed (parts x).2)) = r
    rw [inserted_rank,(M _).target]
    have hc := cap _ x.property
    have h := inserted_rank i (x.val i) (parts x).2.val
    rw [back] at h
    omega
  · intro x
    exact (back x) ▸ inserted_le i (x.val i) ((M _).above (parts x).2)
  · intro x
    calc
      hammingDistance x.val (f x) =
          hammingDistance (i.insertNth (x.val i) (parts x).2.val)
            (i.insertNth (x.val i) ((M _).embed (parts x).2)) := by rw [back]; rfl
      _ ≤ k := by rw [inserted_dist]; exact (M _).distance _

private theorem fix_coordinate {m d k r : ℕ} (B : Finset (Cube (m+1) d))
    (sep : KSeparated (B : Set (Cube (m+1) d)) k) (cap : ∀ x ∈ B, rank x ≤ r)
    (i : Fin (m+1))
    (prev : ∀ (A : Finset (Cube m d)) (s : ℕ), s ≤ r →
      KSeparated (A : Set (Cube m d)) k → (∀ u ∈ A, rank u ≤ s) → Nonempty (Matching A k s)) :
    ∃ M : Matching B k r, ∀ x, M.embed x i = x.val i := by
  apply of_slices B cap i
  intro a
  apply prev _ _ (Nat.sub_le _ _)
  · intro u v hu hv huv hn
    have he : i.insertNth a u ≠ i.insertNth a v := fun h ↦ hn (by
      simpa using congrArg (fun w : Cube (m+1) d ↦ i.removeNth w) h)
    simpa only [inserted_dist] using
      sep (mem_slice.mp hu) (mem_slice.mp hv) (inserted_le i a huv) he
  · intro u hu
    have h := cap _ (mem_slice.mp hu)
    rw [inserted_rank] at h
    omega

private theorem two_blocks_eq {n d k r : ℕ} (e : n = k+k) (B : Finset (Cube n d))
    (sep : KSeparated (B : Set (Cube n d)) k) (cap : ∀ x ∈ B, rank x ≤ r) (hr : r ≤ k*d) :
    Nonempty (Matching B k r) := by
  subst n
  exact two_blocks B sep cap hr

/-- The truncation rank can reach the maximum rank gain on `k` coordinates. -/
theorem exists_matching {n d k r : ℕ} (hn : 2*k ≤ n) (hr : r ≤ k*d)
    (B : Finset (Cube n d)) (sep : KSeparated (B : Set (Cube n d)) k)
    (cap : ∀ x ∈ B, rank x ≤ r) : Nonempty (Matching B k r) := by
  induction n generalizing r with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact two_blocks B sep cap hr
  | succ m ih =>
    by_cases h : 2*k ≤ m
    · exact ⟨(fix_coordinate B sep cap 0 fun A s hs hsep hcap ↦
        ih h (hs.trans hr) A hsep hcap).choose⟩
    · exact two_blocks_eq (by omega) B sep cap hr

/-- Every specified coordinate can be fixed throughout the matching if `n > 2k`. -/
theorem exists_matching_fixing {n d k r : ℕ} (hn : 2*k < n) (hr : r ≤ k*d)
    (B : Finset (Cube n d)) (sep : KSeparated (B : Set (Cube n d)) k)
    (cap : ∀ x ∈ B, rank x ≤ r) (i : Fin n) :
    ∃ M : Matching B k r, ∀ x, M.embed x i = x.val i := by
  cases n with
  | zero => omega
  | succ m =>
    exact fix_coordinate B sep cap i fun A s hs hsep hcap ↦
      exists_matching (by omega) (hs.trans hr) A hsep hcap


/-- The boundary layer of the truncation. -/
def boundary (n d r : ℕ) : Finset (Cube n d) := univ.filter fun x ↦ rank x = r

@[simp] theorem mem_boundary {n d r : ℕ} {x : Cube n d} :
    x ∈ boundary n d r ↔ rank x = r := by simp [boundary]

private theorem image_subset {n d k r : ℕ} {B : Finset (Cube n d)} (M : Matching B k r) :
    univ.map M.embed ⊆ boundary n d r := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_map.mp hy
  exact mem_boundary.mpr (M.target x)

/-- Cardinality holds at the endpoint `n = 2k` as well. -/
theorem card_le_boundary {n d k r : ℕ} (hn : 2*k ≤ n) (hr : r ≤ k*d)
    (B : Finset (Cube n d)) (sep : KSeparated (B : Set (Cube n d)) k)
    (cap : ∀ x ∈ B, rank x ≤ r) : B.card ≤ (boundary n d r).card := by
  obtain ⟨M⟩ := exists_matching hn hr B sep cap
  simpa using card_le_card (image_subset M)

/-- A matching preserving each specified digit controls the sum of rank deficits. -/
theorem rank_deficit_of_fixing {n d k r : ℕ} (rr : r ≤ n*d)
    (B : Finset (Cube n d)) (cap : ∀ x ∈ B, rank x ≤ r)
    (fixing : ∀ i : Fin n, ∃ M : Matching B k r, ∀ x, M.embed x i = x.val i) :
    (∑ x ∈ B, (r - rank x)) + (n*d-r)*B.card ≤ (n*d-r)*(boundary n d r).card := by
  classical
  have per (i : Fin n) : ∑ x ∈ B, (d-(x i).val) ≤ ∑ x ∈ boundary n d r, (d-(x i).val) := by
    obtain ⟨M,h⟩ := fixing i
    have le := sum_le_sum_of_subset (f := fun x : Cube n d ↦ d-(x i).val) (image_subset M)
    rw [sum_map] at le
    simp only [h] at le
    rwa [sum_coe_sort B (fun x ↦ d-(x i).val)] at le
  have total := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ ↦ per i)
  rw [sum_comm, sum_comm (s := univ) (t := boundary n d r)] at total
  have corank (x : Cube n d) : (∑ i, (d-(x i).val)) = n*d-rank x := by
    rw [sum_tsub_distrib]
    · simp [rank]
    · intro i _
      exact Nat.le_of_lt_succ (x i).isLt
  simp_rw [corank] at total
  have endRank (x) (hx : x ∈ boundary n d r) : n*d-rank x = n*d-r := by rw [mem_boundary.mp hx]
  rw [sum_congr rfl endRank, sum_const, nsmul_eq_mul] at total
  have point (x) (hx : x ∈ B) : n*d-rank x = r-rank x + (n*d-r) := by have := cap x hx; omega
  rw [sum_congr rfl point,sum_add_distrib,sum_const,nsmul_eq_mul] at total
  simpa only [Nat.cast_id, Nat.mul_comm (n*d-r)] using total

/-- Each unit by which a selected word falls below the boundary is charged
against the cardinality deficit. -/
theorem rank_deficit {n d k r : ℕ} (hn : 2*k < n) (hr : r ≤ k*d)
    (B : Finset (Cube n d)) (sep : KSeparated (B : Set (Cube n d)) k)
    (cap : ∀ x ∈ B, rank x ≤ r) :
    (∑ x ∈ B, (r - rank x)) + (n*d-r)*B.card ≤ (n*d-r)*(boundary n d r).card := by
  exact rank_deficit_of_fixing (hr.trans (Nat.mul_le_mul_right d (by omega))) B cap
    (exists_matching_fixing hn hr B sep cap)

/-- Above dimension `2k`, the boundary is the unique maximizer in the truncation. -/
theorem boundary_rigidity {n d k r : ℕ} (hn : 2*k < n) (hr : r ≤ k*d)
    (B : Finset (Cube n d)) (sep : KSeparated (B : Set (Cube n d)) k)
    (cap : ∀ x ∈ B, rank x ≤ r) :
    B.card ≤ (boundary n d r).card ∧ (B.card = (boundary n d r).card → B = boundary n d r) := by
  refine ⟨card_le_boundary hn.le hr B sep cap, fun eq ↦ ?_⟩
  have loss := rank_deficit hn hr B sep cap
  rw [eq] at loss
  have zero : (∑ x ∈ B, (r-rank x)) = 0 := by omega
  apply eq_of_subset_of_card_le _ eq.ge
  intro x hx
  apply mem_boundary.mpr
  have hz := (sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ B) ↦ Nat.zero_le (r-rank x))).mp zero x hx
  have := cap x hx
  omega

end WeightedChains.TailMatching
