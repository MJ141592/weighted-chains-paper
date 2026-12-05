import WeightedChains.DThree.Diagonal.Rigidity
import WeightedChains.DThree.Eventual.Blocks

/-! Equality propagation on the two central rank residues of the eleventh square. -/

namespace WeightedChains.DThree.SquareEleven

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

attribute [local irreducible] family

/-- A labelled edge from phase 11 to phase 12. The downward edge attains the
maximum rank change in eleven coordinates, so all eleven change from 3 to 0. -/
def CentralEdge (x y : Word 121) : Prop :=
  phase 11 x = 11 ∧ ((x ≤ y ∧ rank y = rank x + 1) ∨
    (y ≤ x ∧ rank x = rank y + 33 ∧ hammingDistance y x ≤ 11))

/-- The long edges change precisely eleven labelled threes into zeros. -/
theorem downward_iff (x y : Word 121) :
    (y ≤ x ∧ rank x = rank y + 33 ∧ hammingDistance y x ≤ 11) ↔
      ∃ I : Finset (Fin 121), I.card = 11 ∧ (∀ i ∈ I, x i = 3 ∧ y i = 0) ∧
        ∀ i ∉ I, y i = x i := by
  classical
  constructor
  · rintro ⟨hle, hr, hd⟩
    let I := differingCoordinates y x
    have hc : I.card = 11 := by
      have h := rank_sub_le_hammingDistance_mul y x hle
      change rank x - rank y ≤ I.card * 3 at h
      change I.card ≤ 11 at hd
      omega
    have outside (i) (hi : i ∉ I) : y i = x i := by
      by_contra h
      exact hi (mem_filter.mpr ⟨mem_univ i, h⟩)
    have bound (i) : (x i).val ≤ (y i).val + if i ∈ I then 3 else 0 := by
      by_cases hi : i ∈ I
      · simp only [hi, if_true]; have := (x i).isLt; omega
      · simp [hi, outside i hi]
    have equal : ∑ i, (x i).val = ∑ i, ((y i).val + if i ∈ I then 3 else 0) := by
      rw [sum_add_distrib]
      change rank x = rank y + _
      simpa [hc] using hr
    refine ⟨I, hc, ?_, outside⟩
    intro i hi
    have h := (sum_eq_sum_iff_of_le (fun j _ ↦ bound j)).mp equal i (mem_univ _)
    simp only [hi, if_true] at h
    have := (x i).isLt
    constructor
    · apply Fin.ext; change (x i).val = 3; omega
    · apply Fin.ext; change (y i).val = 0; omega
  · rintro ⟨I, hc, inside, outside⟩
    have hd (i) : (x i).val = (y i).val + if i ∈ I then 3 else 0 := by
      by_cases hi : i ∈ I
      · simp [hi, (inside i hi).1, (inside i hi).2]
      · simp [hi, outside i hi]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · change (y i).val ≤ (x i).val
      rw [hd]; omega
    · unfold rank
      simp only [hd, sum_add_distrib]
      simp [hc]
    · rw [← hc]
      apply card_le_card
      intro i hi
      by_contra hn
      exact (mem_filter.mp hi).2 (outside i hn)

private theorem phase_iff (x : Word 121) (r : ℕ) (hr : r < 34) :
    phase 11 x = (r : Phase 11) ↔ rank x % 34 = r := by
  change ((rank x : ℕ) : ZMod 34) = (r : ZMod 34) ↔ _
  rw [ZMod.natCast_eq_natCast_iff]
  change rank x % 34 = r % 34 ↔ _
  rw [Nat.mod_eq_of_lt hr]

theorem CentralEdge.right_phase {x y : Word 121} (h : CentralEdge x y) : phase 11 y = 12 := by
  obtain ⟨hx, ⟨_, hr⟩ | ⟨_, hr, _⟩⟩ := h <;>
    apply (phase_iff y 12 (by norm_num)).mpr <;>
    have := (phase_iff x 11 (by norm_num)).mp hx <;> omega

/-- Separation makes membership exclusive on each labelled central edge. -/
theorem CentralEdge.excludes {x y : Word 121} (h : CentralEdge x y) {B : Finset (Word 121)}
    (sep : KSeparated (B : Set (Word 121)) 11) (hx : x ∈ B) : y ∉ B := by
  intro hy
  obtain ⟨_, ⟨hxy, hr⟩ | ⟨hyx, hr, hd⟩⟩ := h
  · have ne : x ≠ y := fun e ↦ by rw [e] at hr; omega
    have := sep hx hy hxy ne
    have := distance_le_rank_sub hxy
    omega
  · have ne : y ≠ x := fun e ↦ by rw [e] at hr; omega
    exact hd.not_gt (sep hy hx hyx ne)

private theorem rank_bot (n : ℕ) : rank (⊥ : Word n) = 0 :=
  sum_eq_zero (fun _ _ ↦ rfl)

private theorem rank_top (n : ℕ) : rank (⊤ : Word n) = n * 3 := by
  simp [rank, Pi.top_apply]

private theorem rank_below {n : ℕ} (y : Word n) (s : ℕ) (hs : s ≤ rank y) :
    ∃ x ≤ y, rank x = s := by
  obtain ⟨x, _, hxy, hx⟩ := exists_at_offset (bot_le : (⊥ : Word n) ≤ y) s (by
    rw [rank_bot]; omega)
  exact ⟨x, hxy, by simpa only [rank_bot, zero_add] using hx⟩

/-- Successive left ranks have representatives with a common right neighbor.
Reserve eleven coordinates for the downward edge and put rank `s+1` on the rest. -/
theorem successive_left_ranks (s : ℕ) (hs : s % 34 = 11) (hbound : s + 34 ≤ 363) :
    ∃ x z y : Word 121, rank x = s ∧ rank z = s + 34 ∧ CentralEdge x y ∧ CentralEdge z y := by
  obtain ⟨w, _, hw⟩ := rank_below (⊤ : Word 110) (s + 1) (by rw [rank_top]; omega)
  let F := standard 11 110
  let y := F.equiv (⊥, w)
  let z := F.equiv (⊤, w)
  have hy : rank y = s + 1 := by rw [show y = F.equiv (⊥, w) from rfl, F.rank_eq, rank_bot, hw, zero_add]
  have hz : rank z = s + 34 := by
    rw [show z = F.equiv (⊤, w) from rfl, F.rank_eq, rank_top, hw]; omega
  obtain ⟨x, hxy, hx⟩ := rank_below y s (by omega)
  refine ⟨x, z, y, hx, hz, ⟨(phase_iff x 11 (by norm_num)).mpr (hx ▸ hs),
    Or.inl ⟨hxy, by omega⟩⟩, (phase_iff z 11 (by norm_num)).mpr (by omega),
    Or.inr ⟨(F.le_iff ..).mpr ⟨bot_le, le_rfl⟩, by omega, ?_⟩⟩
  change hammingDistance (F.equiv (⊥, w)) (F.equiv (⊤, w)) ≤ 11
  rw [F.dist_eq, dist_self, add_zero]
  unfold hammingDistance
  exact (card_le_univ _).trans_eq (Fintype.card_fin 11)

private theorem left_agreement (B : Finset (Word 121))
    (edge : ∀ x y, CentralEdge x y → (x ∈ B ↔ y ∉ B))
    (a : Word 121) (ha : rank a = 11) (x : Word 121) (hph : phase 11 x = 11) :
    a ∈ B ↔ x ∈ B := by
  have same {s : ℕ} (hs : s % 34 = 11) (u v : Word 121) (hu : rank u = s) (hv : rank v = s) :
      u ∈ B ↔ v ∈ B := by
    apply Diagonal.same_on_layer (c := s) (· ∈ B) _ u v hu hv
    intro x z y hx hz hy hxy hzy
    have up (t : Word 121) (ht : rank t = s) (hle : t ≤ y) : CentralEdge t y :=
      ⟨(phase_iff t 11 (by norm_num)).mpr (ht ▸ hs), Or.inl ⟨hle, by omega⟩⟩
    exact (edge _ _ (up _ hx hxy)).trans (edge _ _ (up _ hz hzy)).symm
  have chain (q : ℕ) (v : Word 121) (hv : rank v = 11 + 34 * q) : a ∈ B ↔ v ∈ B := by
    induction q generalizing v with
    | zero => exact same (by norm_num) a v ha (by omega)
    | succ q ih =>
      let s := 11 + 34 * q
      have hs : s % 34 = 11 := by dsimp [s]; omega
      have hv' : rank v = s + 34 := by dsimp [s]; omega
      have hb := rank_le v
      obtain ⟨u, z, y, hu, hz, hxy, hzy⟩ := successive_left_ranks s hs (by omega)
      exact (ih u hu).trans (((edge _ _ hxy).trans (edge _ _ hzy).symm).trans
        (same (by omega) z v hz hv'))
  apply chain (rank x / 34) x
  have := (phase_iff x 11 (by norm_num)).mp hph
  omega

/-- A separated family supported on the central residues that meets every
labelled central edge is exactly one of the two full residues. -/
theorem eq_residue_of_hits_edges (B : Finset (Word 121))
    (sep : KSeparated (B : Set (Word 121)) 11)
    (sub : B ⊆ family 121 11 11 ∪ family 121 11 12)
    (hits : ∀ x y, CentralEdge x y → x ∈ B ∨ y ∈ B) :
    B = family 121 11 11 ∨ B = family 121 11 12 := by
  classical
  have edge (x y) (he : CentralEdge x y) : x ∈ B ↔ y ∉ B :=
    ⟨he.excludes sep, fun h ↦ (hits x y he).resolve_right h⟩
  obtain ⟨a, _, ha⟩ := rank_below (⊤ : Word 121) 11 (by rw [rank_top]; norm_num)
  have left := left_agreement B edge a ha
  have right (y : Word 121) (hy : phase 11 y = 12) : a ∈ B ↔ y ∉ B := by
    have hr := (phase_iff y 12 (by norm_num)).mp hy
    obtain ⟨x, hxy, hx⟩ := rank_below y (rank y - 1) (Nat.sub_le ..)
    have hp := (phase_iff x 11 (by norm_num)).mpr (by omega)
    exact (left x hp).trans (edge x y ⟨hp, Or.inl ⟨hxy, by omega⟩⟩)
  by_cases h : a ∈ B
  · left
    apply Finset.ext
    intro x
    constructor
    · intro hx
      exact (mem_union.mp (sub hx)).resolve_right (fun hy ↦ (right x (mem_family.mp hy)).mp h hx)
    · intro hx
      exact (left x (mem_family.mp hx)).mp h
  · right
    apply Finset.ext
    intro y
    constructor
    · intro hy
      exact (mem_union.mp (sub hy)).resolve_left (fun hx ↦ h ((left y (mem_family.mp hx)).mpr hy))
    · intro hy
      by_contra hn
      exact h ((right y (mem_family.mp hy)).mpr hn)

end WeightedChains.DThree.SquareEleven
