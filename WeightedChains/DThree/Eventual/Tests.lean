import WeightedChains.DThree.GapCapacity

/-!
# Full chains as tests for a separated family

A test has as many comparable vertices as there are rank residues, with
every pair at Hamming distance at most the separation parameter. It
contains one representative of each residue. Coordinate slices preserve
tests, and every vertex in a block of k coordinates lies on a test.
-/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset
open scoped BigOperators

abbrev Word (n : ℕ) := Cube n 3
abbrev Digit := Fin 4
abbrev Phase (k : ℕ) := ZMod (3 * k + 1)

def phase {n : ℕ} (k : ℕ) (x : Word n) : Phase k := (rank x : ℕ)

def family (n k : ℕ) (r : Phase k) : Finset (Word n) :=
  univ.filter (fun x ↦ phase k x = r)

@[simp] theorem mem_family {n k} {r : Phase k} {x : Word n} :
    x ∈ family n k r ↔ phase k x = r := by simp [family]

theorem phase_inj_on_comparable {n k : ℕ} {x y : Word n} (hxy : x ≤ y)
    (hd : hammingDistance x y ≤ k) (hp : phase k x = phase k y) : x = y := by
  by_contra he
  have hr := rank_strictMono hxy he
  have hs := rank_sub_le_hammingDistance_mul x y hxy
  have hm : rank x ≡ rank y [MOD 3 * k + 1] := (ZMod.natCast_eq_natCast_iff ..).mp hp
  have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hr) hm.dvd'
  omega

def Test {n : ℕ} (k : ℕ) (T : Finset (Word n)) : Prop :=
  T.card = 3 * k + 1 ∧ ∀ x ∈ T, ∀ y ∈ T,
    (x ≤ y ∨ y ≤ x) ∧ hammingDistance x y ≤ k

theorem Test.phase_inj {n k : ℕ} {T : Finset (Word n)} (hT : Test k T) :
    Set.InjOn (phase k) (T : Set (Word n)) := by
  intro x hx y hy hp
  obtain ⟨h | h, hd⟩ := hT.2 x hx y hy
  · exact phase_inj_on_comparable h hd hp
  · exact (phase_inj_on_comparable h ((hammingDistance_comm x y) ▸ hd) hp.symm).symm

theorem Test.phase_exists {n k : ℕ} {T : Finset (Word n)} (hT : Test k T) (r : Phase k) :
    ∃ x ∈ T, phase k x = r := by
  have hall : T.image (phase k) = univ := eq_univ_of_card _ (by
    rw [card_image_of_injOn hT.phase_inj, hT.1, ZMod.card])
  exact mem_image.mp (hall ▸ mem_univ r)

theorem Test.card_family {n k : ℕ} {T : Finset (Word n)} (hT : Test k T) (r : Phase k) :
    (T.filter (fun x ↦ phase k x = r)).card = 1 := by
  obtain ⟨x, hx, hxr⟩ := hT.phase_exists r
  apply card_eq_one.mpr
  refine ⟨x, ?_⟩
  ext y
  simp only [mem_filter, mem_singleton]
  exact ⟨fun ⟨hy, he⟩ ↦ hT.phase_inj hy hx (he.trans hxr.symm), fun he ↦ he ▸ ⟨hx, hxr⟩⟩

theorem Test.card_separated {n k : ℕ} {T B : Finset (Word n)} (hT : Test k T)
    (hB : KSeparated (B : Set (Word n)) k) : (T.filter (· ∈ B)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxt, hxb⟩ := mem_filter.mp hx
  obtain ⟨hyt, hyb⟩ := mem_filter.mp hy
  obtain ⟨h | h, hd⟩ := hT.2 x hxt y hyt
  · by_contra hn
    exact hd.not_gt (hB hxb hyb h hn)
  · by_contra hn
    rw [hammingDistance_comm] at hd
    exact hd.not_gt (hB hyb hxb h (Ne.symm hn))

/-- An interval path visits every integer rank exactly once. -/
structure IntervalPath {n : ℕ} (a b : Word n) (P : Finset (Word n)) : Prop where
  bounds : ∀ x ∈ P, a ≤ x ∧ x ≤ b
  chain : ∀ x ∈ P, ∀ y ∈ P, x ≤ y ∨ y ≤ x
  ranks : ∀ s, rank a ≤ s → s ≤ rank b → ∃ x ∈ P, rank x = s

theorem interval_path {n : ℕ} (a b : Word n) (hab : a ≤ b) :
    ∃ P, IntervalPath a b P := by
  generalize hh : rank b - rank a = h
  induction h generalizing a with
  | zero =>
    have he : a = b := by
      by_contra hn
      have := rank_strictMono hab hn
      omega
    subst b
    exact ⟨{a}, by constructor <;> simp_all; omega⟩
  | succ h ih =>
    obtain ⟨v, hav, hvb, hv⟩ := DThree.exists_at_offset hab 1 (by omega)
    obtain ⟨P, hP⟩ := ih v hvb (by omega)
    refine ⟨insert a P, ?_⟩
    constructor
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hav.trans (hP.bounds x hx).1, (hP.bounds x hx).2⟩
    · intro x hx y hy
      rcases mem_insert.mp hx with hx | hx
      · rw [hx]
        rcases mem_insert.mp hy with hy | hy
        · exact Or.inl hy.ge
        · exact Or.inl (hav.trans (hP.bounds _ hy).1)
      · rcases mem_insert.mp hy with hy | hy
        · rw [hy]
          exact Or.inr (hav.trans (hP.bounds _ hx).1)
        · exact hP.chain _ hx _ hy
    · intro s hs hb
      by_cases he : rank a = s
      · exact ⟨a, mem_insert_self .., he⟩
      · obtain ⟨x, hx, hr⟩ := hP.ranks s (by omega) hb
        exact ⟨x, mem_insert_of_mem hx, hr⟩

theorem IntervalPath.join {n : ℕ} {a b c : Word n} {P Q : Finset (Word n)}
    (hp : IntervalPath a b P) (hq : IntervalPath b c Q) (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalPath a c (P ∪ Q) := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact ⟨(hp.bounds x hx).1, (hp.bounds x hx).2.trans hbc⟩
    · exact ⟨hab.trans (hq.bounds x hx).1, (hq.bounds x hx).2⟩
  · intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hp.chain x hx y hy
    · exact Or.inl ((hp.bounds x hx).2.trans (hq.bounds y hy).1)
    · exact Or.inr ((hp.bounds y hy).2.trans (hq.bounds x hx).1)
    · exact hq.chain x hx y hy
  · intro s hs hc
    by_cases hb : s ≤ rank b
    · obtain ⟨x, hx, hr⟩ := hp.ranks s hs hb
      exact ⟨x, mem_union_left _ hx, hr⟩
    · obtain ⟨x, hx, hr⟩ := hq.ranks s (by omega) hc
      exact ⟨x, mem_union_right _ hx, hr⟩

theorem IntervalPath.card {n : ℕ} {a b : Word n} {P : Finset (Word n)}
    (hp : IntervalPath a b P) : P.card = rank b + 1 - rank a := by
  have hi : Set.InjOn rank (P : Set (Word n)) := by
    intro x hx y hy he
    rcases hp.chain _ hx _ hy with h | h <;> by_contra hn
    · exact (rank_strictMono h hn).ne he
    · exact (rank_strictMono h (Ne.symm hn)).ne he.symm
  have he : P.image rank = Icc (rank a) (rank b) := by
    ext s
    simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨x, hx, he⟩ ↦ he ▸ ⟨rank_mono (hp.bounds x hx).1, rank_mono (hp.bounds x hx).2⟩,
      fun ⟨ha, hb⟩ ↦ hp.ranks s ha hb⟩
  rw [← card_image_of_injOn hi, he, Nat.card_Icc]

theorem IntervalPath.full_test {k : ℕ} {P : Finset (Word k)}
    (h : IntervalPath ⊥ ⊤ P) : Test k P := by
  have hb : rank (⊥ : Word k) = 0 := by
    unfold rank
    exact sum_eq_zero (fun _ _ ↦ rfl)
  have ht : rank (⊤ : Word k) = k*3 := by simp [rank, Pi.top_apply]
  refine ⟨by rw [h.card, hb, ht]; omega, fun x hx y hy ↦ ⟨h.chain x hx y hy, ?_⟩⟩
  change (differingCoordinates x y).card ≤ k
  simpa using card_le_univ (differingCoordinates x y)

theorem test_through {k : ℕ} (v : Word k) : ∃ T, Test k T ∧ v ∈ T := by
  obtain ⟨P, hp⟩ := interval_path (⊥ : Word k) v bot_le
  obtain ⟨Q, hq⟩ := interval_path v (⊤ : Word k) le_top
  have hh := hp.join hq bot_le le_top
  obtain ⟨x, hx, he⟩ := hp.ranks (rank v) (rank_mono (bot_le : (⊥ : Word k) ≤ v)) le_rfl
  have heq : x = v := by
    by_contra hn
    exact (rank_strictMono (hp.bounds x hx).2 hn).ne he
  exact ⟨P ∪ Q, hh.full_test, mem_union_left _ (heq ▸ hx)⟩

end WeightedChains.DThree.Eventual
