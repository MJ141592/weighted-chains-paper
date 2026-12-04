import WeightedChains.DThree.Eventual.Tests
import WeightedChains.DThree.LayerExchange

/-!
# Local recognition by full chains

Meeting every test in a box of dimension k+1 forces a single rank
residue. Two chains through opposite sides of a rank-two diamond force
equal membership at the middle vertices.
-/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset

def Hits {n : ℕ} (k : ℕ) (B : Finset (Word n)) : Prop :=
  ∀ T, Test k T → (T.filter (· ∈ B)).card = 1

private def floorAt {n : ℕ} (i : Fin n) (t : Digit) : Word n :=
  fun j ↦ if j = i then t else 0

private def ceilAt {n : ℕ} (i : Fin n) (t : Digit) : Word n :=
  fun j ↦ if j = i then t else 3

private theorem floor_le {n : ℕ} (i : Fin n) (x : Word n) : floorAt i (x i) ≤ x := by
  intro j
  by_cases h : j = i <;> simp [floorAt, h]

private theorem le_ceil {n : ℕ} (i : Fin n) (x : Word n) : x ≤ ceilAt i (x i) := by
  intro j
  by_cases h : j = i
  · simp [ceilAt, h]
  · simpa [ceilAt, h, Fin.le_def] using Nat.le_of_lt_succ (x j).isLt

private theorem rank_floor {n : ℕ} (i : Fin n) (t : Digit) : rank (floorAt i t) = t.val := by
  simp [rank, floorAt, apply_ite Fin.val]

private theorem rank_ceil {k : ℕ} (i : Fin (k+1)) (t : Digit) :
    rank (ceilAt i t) = t.val + 3*k := by
  unfold rank
  rw [← add_sum_erase _ _ (mem_univ i)]
  have h (j) (hj : j ∈ univ.erase i) : ((ceilAt i t j).val) = 3 := by
    simp [ceilAt, (mem_erase.mp hj).1]
  rw [sum_congr rfl h]
  simp [ceilAt, Nat.mul_comm]

private theorem fixed_distance {k : ℕ} {i : Fin (k+1)} {x y : Word (k+1)}
    (he : x i = y i) : hammingDistance x y ≤ k := by
  have hs : differingCoordinates x y ⊆ univ.erase i := by
    intro j hj
    apply mem_erase.mpr
    exact ⟨fun h ↦ (mem_filter.mp hj).2 (h ▸ he), mem_univ _⟩
  simpa [hammingDistance] using card_le_card hs

private theorem fibre_test {k : ℕ} {i : Fin (k+1)} {t : Digit} {P : Finset (Word (k+1))}
    (hp : IntervalPath (floorAt i t) (ceilAt i t) P) : Test k P := by
  refine ⟨by rw [hp.card, rank_floor, rank_ceil]; omega, ?_⟩
  intro x hx y hy
  have hv (z) (hz : z ∈ P) : z i = t := by
    have h := hp.bounds z hz
    exact le_antisymm (by simpa [ceilAt] using h.2 i) (by simpa [floorAt] using h.1 i)
  exact ⟨hp.chain x hx y hy, fixed_distance ((hv x hx).trans (hv y hy).symm)⟩

/-- Insert a diamond midpoint between two fixed portions of a saturated path. -/
theorem IntervalPath.bridge {n : ℕ} {a p x u b : Word n} {P Q : Finset (Word n)}
    (hP : IntervalPath a p P) (hQ : IntervalPath u b Q) (hap : a ≤ p) (hub : u ≤ b)
    (hpx : p ≤ x) (hxu : x ≤ u) (hrx : rank x = rank p + 1)
    (hru : rank u = rank x + 1) : IntervalPath a b (insert x (P ∪ Q)) := by
  constructor
  · intro z hz
    rcases mem_insert.mp hz with he | hz
    · exact he ▸ ⟨hap.trans hpx, hxu.trans hub⟩
    · rcases mem_union.mp hz with h | h
      · exact ⟨(hP.bounds z h).1, (hP.bounds z h).2.trans (hpx.trans (hxu.trans hub))⟩
      · exact ⟨(hap.trans (hpx.trans hxu)).trans (hQ.bounds z h).1, (hQ.bounds z h).2⟩
  · have side (z) (hz : z ∈ P ∪ Q) : z ≤ x ∨ x ≤ z := by
      rcases mem_union.mp hz with h | h
      · exact Or.inl ((hP.bounds z h).2.trans hpx)
      · exact Or.inr (hxu.trans (hQ.bounds z h).1)
    intro y hy z hz
    rcases mem_insert.mp hy with he | hy
    · subst y
      rcases mem_insert.mp hz with he | hz
      · exact Or.inr he.le
      · exact (side z hz).symm
    · rcases mem_insert.mp hz with he | hz
      · exact he ▸ side y hy
      · rcases mem_union.mp hy with hy | hy <;> rcases mem_union.mp hz with hz | hz
        · exact hP.chain y hy z hz
        · exact Or.inl ((hP.bounds y hy).2.trans ((hpx.trans hxu).trans (hQ.bounds z hz).1))
        · exact Or.inr ((hP.bounds z hz).2.trans ((hpx.trans hxu).trans (hQ.bounds y hy).1))
        · exact hQ.chain y hy z hz
  · intro s ha hb
    by_cases hp : s ≤ rank p
    · obtain ⟨v,hv,he⟩ := hP.ranks s ha hp
      exact ⟨v, mem_insert_of_mem (mem_union_left _ hv), he⟩
    by_cases hu : rank u ≤ s
    · obtain ⟨v,hv,he⟩ := hQ.ranks s hu hb
      exact ⟨v, mem_insert_of_mem (mem_union_right _ hv), he⟩
    exact ⟨x, mem_insert_self .., by omega⟩

private theorem diamond {k : ℕ} (hk : 2 ≤ k) {B : Finset (Word (k+1))} (hB : Hits k B)
    {p x y u : Word (k+1)} (hpx : p ≤ x) (hxu : x ≤ u) (hpy : p ≤ y) (hyu : y ≤ u)
    (hx : rank x = rank p+1) (hy : rank y = rank p+1) (hu : rank u = rank p+2) :
    x ∈ B ↔ y ∈ B := by
  obtain ⟨i, hi⟩ : ∃ i, p i = u i := by
    by_contra! hn
    have he : differingCoordinates p u = univ := by ext; simp [differingCoordinates, hn]
    have hd := DThree.distance_le_rank_sub (hpx.trans hxu)
    simp [hammingDistance, he, hu] at hd
    omega
  let a := floorAt i (p i)
  let b := ceilAt i (p i)
  have hap : a ≤ p := floor_le i p
  have hub : u ≤ b := by simpa [b, hi] using le_ceil i u
  obtain ⟨P,hP⟩ := interval_path a p hap
  obtain ⟨Q,hQ⟩ := interval_path u b hub
  have counts (z) (hpz : p ≤ z) (hzu : z ≤ u) (hz : rank z = rank p + 1) :
      ((P ∪ Q).filter (· ∈ B)).card + (if z ∈ B then 1 else 0) = 1 := by
    have ht := hB _ (fibre_test (hP.bridge hQ hap hub hpz hzu hz (by omega)))
    have hnot : z ∉ P ∪ Q := by
      intro hin
      rcases mem_union.mp hin with hin | hin
      · have := rank_mono (hP.bounds z hin).2; omega
      · have := rank_mono (hQ.bounds z hin).1; omega
    by_cases hbz : z ∈ B <;> simpa [filter_insert, hbz, hnot] using ht
  have h1 := counts x hpx hxu hx
  have h2 := counts y hpy hyu hy
  split_ifs at * <;> simp_all

private theorem rank_inf_sup {n : ℕ} (x y : Word n) :
    rank (x ⊓ y) + rank (x ⊔ y) = rank x + rank y := by
  unfold rank
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change min (x i).val (y i).val + max (x i).val (y i).val = _
  omega

/-- Diamond exchanges connect the membership indicators throughout each rank. -/
theorem same_rank_of_diamonds {n : ℕ} {B : Finset (Word n)}
    (switch : ∀ {p x y u : Word n}, p≤x → x≤u → p≤y → y≤u →
      rank x=rank p+1 → rank y=rank p+1 → rank u=rank p+2 → (x∈B ↔ y∈B))
    (x y : Word n) (he : rank x=rank y) : x∈B ↔ y∈B := by
  generalize ha : rank x - rank (x ⊓ y) = a
  induction a generalizing x with
  | zero =>
    have hinf : x ⊓ y = x := by
      by_contra hn
      have := rank_strictMono (inf_le_left : x ⊓ y ≤ x) hn
      omega
    have hxy : x ≤ y := hinf ▸ (inf_le_right : x ⊓ y ≤ y)
    have hx : x = y := by
      by_contra hn
      exact (rank_strictMono hxy hn).ne he
    rw [hx]
  | succ a ih =>
    let l := x ⊓ y
    change rank x - rank l = a + 1 at ha
    have hl : rank l < rank x := by omega
    obtain ⟨p, hlp, hpx, hp⟩ := DThree.exists_at_offset (show l ≤ x from inf_le_left) a (by omega)
    obtain ⟨v, hlv, hvy, hv⟩ := DThree.exists_at_offset (show l ≤ y from inf_le_right) 1 (by omega)
    have hpy : p ⊓ y = l := le_antisymm (inf_le_inf_right _ hpx) (le_inf hlp inf_le_right)
    have hxv : x ⊓ v = l := le_antisymm (inf_le_inf_left _ hvy) (le_inf inf_le_left hlv)
    have hpv : p ⊓ v = l := le_antisymm ((inf_le_inf_right _ hpx).trans hxv.le) (le_inf hlp hlv)
    let z := p ⊔ v
    let u := x ⊔ v
    have hz : rank z = rank x := by
      have h := rank_inf_sup p v
      rw [hpv] at h
      change rank (p ⊔ v) = _
      change rank x - rank l = a + 1 at ha
      omega
    have hu : rank u = rank x + 1 := by
      have h := rank_inf_sup x v
      rw [hxv] at h
      change rank (x ⊔ v) = _
      omega
    have hzinf : z ⊓ y = v := by
      change (p ⊔ v) ⊓ y = v
      rw [inf_sup_right, hpy, inf_eq_left.mpr hvy, sup_eq_right.mpr hlv]
    change rank x - rank l = a + 1 at ha
    have hmem := switch hpx (show x ≤ u from le_sup_left)
      (show p ≤ z from le_sup_left) (sup_le_sup_right hpx v) (by omega) (by omega) (by omega)
    exact hmem.trans (ih z (hz.trans he) (by rw [hz, hzinf, hv]; omega))

/-- All points of a given rank have the same membership. -/
theorem Hits.same_rank {k : ℕ} {B : Finset (Word (k+1))} (hB : Hits k B) (hk : 2 ≤ k)
    (x y : Word (k+1)) (he : rank x = rank y) : x ∈ B ↔ y ∈ B :=
  same_rank_of_diamonds (diamond hk hB) x y he


private theorem Hits.window {k : ℕ} (hk : 2 ≤ k) {B : Finset (Word (k+1))} (hB : Hits k B)
    (t : Digit) : ∃! s, t.val ≤ s ∧ s < t.val + (3*k+1) ∧ ∃ x ∈ B, rank x = s := by
  let i : Fin (k+1) := 0
  have hab : floorAt i t ≤ ceilAt i t := by
    intro j
    by_cases h : j = i <;> simp [floorAt, ceilAt, h]
  obtain ⟨P,hP⟩ := interval_path _ _ hab
  obtain ⟨x,hx⟩ := card_eq_one.mp (hB P (fibre_test hP))
  have hxmem : x ∈ P ∧ x ∈ B := mem_filter.mp (hx ▸ mem_singleton_self x)
  have hbounds := hP.bounds x hxmem.1
  have hl := rank_mono hbounds.1
  have hu := rank_mono hbounds.2
  rw [rank_floor] at hl
  rw [rank_ceil] at hu
  refine ⟨rank x, ⟨hl, by omega, x, hxmem.2, rfl⟩, ?_⟩
  rintro s ⟨hs,ht,y,hy,he⟩
  obtain ⟨z,hz,hze⟩ := hP.ranks s (by rwa [rank_floor]) (by rw [rank_ceil]; omega)
  have hzB := (hB.same_rank hk y z (he.trans hze.symm)).mp hy
  have hzx : z = x := mem_singleton.mp (hx ▸ mem_filter.mpr ⟨hz,hzB⟩)
  exact hze.symm.trans (congrArg rank hzx)

private theorem window_period {f : ℕ → Prop} {a M : ℕ}
    (h0 : ∃! u, a ≤ u ∧ u < a + M ∧ f u)
    (h1 : ∃! u, a + 1 ≤ u ∧ u < (a+1)+M ∧ f u) (_hM : 0 < M) :
    f a ↔ f (a+M) := by
  obtain ⟨u, ⟨hu1,hu2,fu⟩, unique0⟩ := h0
  obtain ⟨v, ⟨hv1,hv2,fv⟩, unique1⟩ := h1
  constructor
  · intro ha
    have he := unique0 a ⟨le_rfl,by omega,ha⟩
    by_cases hv : v < a+M
    · have := unique0 v ⟨by omega,hv,fv⟩; omega
    · exact (show v = a+M by omega) ▸ fv
  · intro ha
    have he := unique1 (a+M) ⟨by omega,by omega,ha⟩
    by_cases hu : a+1 ≤ u
    · have := unique1 u ⟨hu,by omega,fu⟩; omega
    · exact (show u = a by omega) ▸ fu

/-- Meeting every test exactly once forces one global rank residue. -/
theorem Hits.eq_family {k : ℕ} {B : Finset (Word (k+1))} (hB : Hits k B) (hk : 2 ≤ k) :
    ∃ r : Phase k, B = family (k+1) k r := by
  let f (s : ℕ) := ∃ x ∈ B, rank x = s
  have win (a : ℕ) (ha : a ≤ 3) : ∃! u, a ≤ u ∧ u < a+(3*k+1) ∧ f u :=
    hB.window hk ⟨a,by omega⟩
  obtain ⟨r, ⟨_,hr,hfr⟩, hu⟩ := win 0 (by omega)
  have base (s : ℕ) (hs : s < 3*k+1) : f s ↔ s = r :=
    ⟨fun hf ↦ hu s ⟨Nat.zero_le _,by simpa using hs,hf⟩, fun e ↦ e ▸ hfr⟩
  have per (a : ℕ) (ha : a < 3) : f a ↔ f (a+(3*k+1)) :=
    window_period (win a (by omega)) (win (a+1) (by omega)) (by omega)
  refine ⟨(r : Phase k), ?_⟩
  ext x
  have hmem : x ∈ B ↔ f (rank x) := by
    refine ⟨fun hx ↦ ⟨x,hx,rfl⟩, ?_⟩
    rintro ⟨y,hy,he⟩
    exact (hB.same_rank hk y x he).mp hy
  rw [hmem, mem_family]
  change f (rank x) ↔ ((rank x : ℕ) : ZMod (3*k+1)) = (r : ZMod (3*k+1))
  rw [ZMod.natCast_eq_natCast_iff]
  change f (rank x) ↔ rank x % (3*k+1) = r % (3*k+1)
  have hr' : r < 3*k+1 := by simpa using hr
  rw [Nat.mod_eq_of_lt hr']
  by_cases hs : rank x < 3*k+1
  · rw [Nat.mod_eq_of_lt hs]
    exact base _ hs
  · let a := rank x - (3*k+1)
    have hl := rank_le x
    have ha : a < 3 := by dsimp [a]; omega
    have he : rank x = a+(3*k+1) := by dsimp [a]; omega
    rw [he, ← per a ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a < 3*k+1)]
    exact base _ (by omega)

end WeightedChains.DThree.Eventual
