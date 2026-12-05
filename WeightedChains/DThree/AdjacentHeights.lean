import WeightedChains.DThree.Eventual.Blocks
import WeightedChains.DThree.LayerExchange

/-!
# Labelled heights for adjacent rank residues

On the four-letter cube, every separated family supported on two adjacent
rank residues is the zero fibre of an increasing integer height of period
`3*k+2`. The same construction works at every larger period. A full
`k`-coordinate face shows that the common period is sharp.
-/

namespace WeightedChains.DThree.AdjacentHeights

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

/-- Strict increase and face span for a height of positive period `q`. -/
structure Admissible {n : ℕ} (k q : ℕ) (f : Word n → ℤ) : Prop where
  positive : 0 < q
  bounds : ∀ {x y}, x ≤ y → x ≠ y → hammingDistance x y ≤ k →
    f x < f y ∧ f y < f x + q

/-- Summing unit increments along an interval shows that a height grows at
least as fast as ordinary rank, even across more than `k` coordinates. -/
theorem Admissible.rank_growth {n k q : ℕ} {f : Word n → ℤ} (hf : Admissible k q f)
    (hk : 0 < k) {x y : Word n} (hxy : x ≤ y) :
    f x + ((rank y - rank x : ℕ) : ℤ) ≤ f y := by
  generalize hgap : rank y - rank x = g
  induction g generalizing x with
  | zero =>
    have eq : x = y := by
      by_contra ne
      have := rank_strictMono hxy ne
      omega
    simp [eq]
  | succ g ih =>
    obtain ⟨u, hxu, huy, hu⟩ := DThree.exists_at_offset hxy 1 (by omega)
    have ne : x ≠ u := by rintro rfl; omega
    have dist := DThree.distance_le_rank_sub hxu
    have step := (hf.bounds hxu ne (by omega)).1
    have rest := ih (x := u) huy (by omega)
    omega

theorem Admissible.strictMono {n k q : ℕ} {f : Word n → ℤ} (hf : Admissible k q f)
    (hk : 0 < k) : StrictMono f := by
  intro x y h
  have := hf.rank_growth hk h.le
  have := rank_strictMono h.le h.ne
  omega

/-- The bound holds between arbitrary words of a common face, including
incomparable words. The face is the interval from `b` to `t`. -/
theorem Admissible.face_span {n k q : ℕ} {f : Word n → ℤ} (hf : Admissible k q f)
    (hk : 0 < k) {b t x y : Word n} (hx : x ∈ Set.Icc b t) (hy : y ∈ Set.Icc b t)
    (hd : hammingDistance b t ≤ k) : f y - f x < q := by
  have mono := (hf.strictMono hk).monotone
  have lower := mono hx.1
  have upper := mono hy.2
  rcases eq_or_ne b t with rfl | ne
  · have := hf.positive
    omega
  · have span := (hf.bounds (hx.1.trans hx.2) ne hd).2
    omega

/-- The labelled words at height zero modulo the prescribed period. -/
def zeroFibre {n : ℕ} (q : ℕ) (f : Word n → ℤ) : Set (Word n) :=
  {x | (f x : ZMod q) = 0}

/-- The two allowed residues refer to ordinary rank. -/
def AdjacentSupport {n k : ℕ} (s : Phase k) (F : Set (Word n)) : Prop :=
  ∀ ⦃x⦄, x ∈ F → phase k x = s ∨ phase k x = s + 1

/-- Position within a rank block. Only the first two ranks can change position. -/
noncomputable def offset (d : ℤ) (selected : Prop) : ℤ := by
  classical
  exact if d = 0 then (if selected then 0 else -1) else
    if d = 1 ∧ selected then 0 else d

private theorem offset_bounds {d m : ℤ} (hd : 0 ≤ d) (hm : d < m) (P : Prop) :
    -1 ≤ offset d P ∧ offset d P < m := by
  classical
  unfold offset
  split_ifs <;> omega

private theorem offset_lt {d e : ℤ} {P Q : Prop} (hd : 0 ≤ d) (hde : d < e)
    (hPQ : ¬ (P ∧ Q)) : offset d P < offset e Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp_all only [offset, and_true, and_false, if_true, if_false] <;>
    split_ifs <;> omega

private noncomputable def lift (m q a : ℤ) (P : Prop) : ℤ :=
  q * (a / m) + offset (a % m) P

private theorem lift_lt {m q a b : ℤ} {P Q : Prop} (hm : 0 < m) (hq : m < q)
    (hab : a < b) (hPQ : ¬ (P ∧ Q)) : lift m q a P < lift m q b Q := by
  have da := Int.emod_nonneg a hm.ne'
  have db := Int.emod_nonneg b hm.ne'
  rcases (Int.ediv_le_ediv hm hab.le).lt_or_eq with hj | hj
  · have oa := offset_bounds da (Int.emod_lt_of_pos a hm) P
    have ob := offset_bounds db (Int.emod_lt_of_pos b hm) Q
    have step := mul_le_mul_of_nonneg_left (show a / m + 1 ≤ b / m by omega)
      (show 0 ≤ q by omega)
    rw [mul_add, mul_one] at step
    unfold lift
    omega
  · have ha := Int.emod_add_mul_ediv a m
    have hb := Int.emod_add_mul_ediv b m
    rw [hj] at ha
    unfold lift
    rw [hj]
    have := offset_lt (e := b % m) da (by omega) hPQ
    omega

private theorem lift_period {m : ℤ} (hm : 0 < m) (q a : ℤ) (P : Prop) :
    lift m q (a + m) P = lift m q a P + q := by
  unfold lift
  rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl m), Int.ediv_self hm.ne']
  ring

/-- At rank `r`, write `r-s = m*j+d` with `m=3*k+1` and `0≤d<m`.
The height is `q*j+d`, decreased by one on unselected words at `d=0` and
on selected words at `d=1`. This also handles the wrap between the last
ordinary rank residue and residue zero. -/
noncomputable def adjacentHeight {n k : ℕ} (s : Phase k) (q : ℕ)
    (F : Set (Word n)) (x : Word n) : ℤ :=
  lift (3*k+1 : ℕ) q ((rank x : ℤ) - (s.val : ℤ)) (x ∈ F)

/-- Separation gives the two strict height inequalities on every comparable
pair in a common face, including the bottom and top of a full face. -/
theorem adjacentHeight_admissible {n k q : ℕ} (hq : 3*k+1 < q) (s : Phase k)
    {F : Set (Word n)} (sep : KSeparated F k) :
    Admissible k q (adjacentHeight s q F) := by
  refine ⟨by omega, ?_⟩
  intro x y hxy hne hd
  let m : ℤ := (3*k+1 : ℕ)
  let a : ℤ := (rank x : ℤ) - (s.val : ℤ)
  let b : ℤ := (rank y : ℤ) - (s.val : ℤ)
  have hm : 0 < m := by dsimp [m]; omega
  have hq' : m < q := by dsimp [m]; exact_mod_cast hq
  have hab : a < b := by
    have hr := rank_strictMono hxy hne
    dsimp [a, b]
    omega
  have hba : b < a + m := by
    have hr := rank_sub_le_hammingDistance_mul x y hxy
    dsimp [a, b, m]
    omega
  have disjoint : ¬ (x ∈ F ∧ y ∈ F) := fun h ↦ hd.not_gt (sep h.1 h.2 hxy hne)
  refine ⟨lift_lt hm hq' hab disjoint, ?_⟩
  change lift m q b (y ∈ F) < lift m q a (x ∈ F) + q
  rw [← lift_period hm]
  exact lift_lt hm hq' hba (fun h ↦ disjoint h.symm)

private theorem lift_zero_iff {m : ℤ} {q : ℕ} (hm : 0 < m) (hq : m < q)
    (a : ℤ) (P : Prop) (hs : P → a % m = 0 ∨ a % m = 1) :
    (lift m q a P : ZMod q) = 0 ↔ P := by
  classical
  have hmod : (lift m q a P : ZMod q) = (offset (a % m) P : ℤ) := by
    simp [lift]
  rw [hmod, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have bounds := offset_bounds (Int.emod_nonneg a hm.ne') (Int.emod_lt_of_pos a hm) P
  constructor
  · intro h
    have hz : offset (a % m) P = 0 := by
      by_cases nonneg : 0 ≤ offset (a % m) P
      · exact Int.eq_zero_of_dvd_of_nonneg_of_lt nonneg (by omega) h
      · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (neg_nonneg.mpr (le_of_not_ge nonneg))
          (show -(offset (a % m) P) < q by omega) (dvd_neg.mpr h)
        omega
    by_contra hP
    by_cases dz : a % m = 0
    · rw [offset, if_pos dz, if_neg hP] at hz
      omega
    · rw [offset, if_neg dz, if_neg (fun h ↦ hP h.2)] at hz
      exact dz hz
  · intro hP
    rcases hs hP with h | h <;> simp [offset, h, hP]

/-- The explicit height realizes the prescribed labelled family exactly. -/
theorem adjacentHeight_zeroFibre {n k q : ℕ} (hk : 0 < k) (hq : 3*k+1 < q)
    {s : Phase k} {F : Set (Word n)} (hs : AdjacentSupport s F) :
    zeroFibre q (adjacentHeight s q F) = F := by
  ext x
  apply lift_zero_iff (m := (3*k+1 : ℕ)) (by positivity) (by exact_mod_cast hq)
  intro hx
  have hcast : (((rank x : ℤ) - (s.val : ℤ) : ℤ) : Phase k) = phase k x - s := by
    simp [phase, ZMod.natCast_val, ZMod.cast_id]
  have hd := ZMod.val_intCast (n := 3*k+1) ((rank x : ℤ) - (s.val : ℤ))
  rw [hcast] at hd
  rw [← hd]
  rcases hs hx with h | h
  · left
    simp [h]
  · right
    simp [h, ZMod.val_one'' (show 3*k+1 ≠ 1 by omega)]

/-- Every separated family in the two phases has the same available period
`3*k+2`, independently of dimension and of which labelled words were chosen. -/
theorem adjacentHeight_certificate {n k : ℕ} (hk : 0 < k) (s : Phase k)
    (F : Set (Word n)) (sep : KSeparated F k) (hs : AdjacentSupport s F) :
    Admissible k (3*k+2) (adjacentHeight s (3*k+2) F) ∧
      zeroFibre (3*k+2) (adjacentHeight s (3*k+2) F) = F :=
  ⟨adjacentHeight_admissible (by omega) s sep, adjacentHeight_zeroFibre hk (by omega) hs⟩

/-- Every residue fibre of an admissible height is separated. -/
theorem Admissible.separated {n k q : ℕ} {f : Word n → ℤ} (hf : Admissible k q f)
    (r : ZMod q) : KSeparated {x | (f x : ZMod q) = r} k := by
  intro x y hx hy hxy hne
  by_contra! hd
  obtain ⟨lower, upper⟩ := hf.bounds hxy hne hd
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (f x) (f y) q).mp (hx.trans hy.symm)
  have := Int.le_of_dvd (sub_pos.mpr lower) hdvd
  omega

/-- A test on a full face contains `3*k+1` distinct height residues.
An empty zero fibre needs room for one more residue. -/
theorem Admissible.period_gt_of_empty {n k q : ℕ} {f : Word n → ℤ}
    (hf : Admissible k q f) (hn : k ≤ n) (empty : zeroFibre q f = ∅) : 3*k+1 < q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨T, ht, _⟩ := test_through (⊥ : Word k)
  let U := T.map ((standard k r).left (⊥ : Word r))
  have hu : Test k U := (standard k r).left_test _ ht
  have : NeZero q := ⟨hf.positive.ne'⟩
  let colour (x : Word (k+r)) : ZMod q := f x
  have inj : Set.InjOn colour (U : Set _) := by
    intro x hx y hy eq
    by_contra hne
    obtain ⟨hxy | hyx, hd⟩ := hu.2 x hx y hy
    · exact hd.not_gt (hf.separated (colour y) eq rfl hxy hne)
    · rw [hammingDistance_comm] at hd
      exact hd.not_gt (hf.separated (colour x) eq.symm rfl hyx (Ne.symm hne))
  have missing : U.image colour ⊆ (univ : Finset (ZMod q)).erase 0 := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    refine mem_erase.mpr ⟨fun hz ↦ ?_, mem_univ _⟩
    have hx : x ∈ zeroFibre q f := hz
    simp [empty] at hx
  have count := card_le_card missing
  rw [card_image_of_injOn inj, hu.1, card_erase_of_mem (mem_univ _), card_univ,
    ZMod.card] at count
  have := hf.positive
  omega

/-- In every dimension at least `k`, the periods available simultaneously
for all separated families on a fixed pair of adjacent phases are exactly
the integers at least `3*k+2`. -/
theorem common_period_iff {n k q : ℕ} (hk : 0 < k) (hn : k ≤ n) (s : Phase k) :
    (∀ F : Set (Word n), KSeparated F k → AdjacentSupport s F →
      ∃ f, Admissible k q f ∧ zeroFibre q f = F) ↔ 3*k+2 ≤ q := by
  constructor
  · intro hall
    obtain ⟨f, hf, empty⟩ := hall ∅ (by simp [KSeparated]) (fun _ hx ↦ hx.elim)
    have := hf.period_gt_of_empty hn empty
    omega
  · intro hq F sep hs
    exact ⟨_, adjacentHeight_admissible (by omega) s sep, adjacentHeight_zeroFibre hk (by omega) hs⟩

end WeightedChains.DThree.AdjacentHeights
