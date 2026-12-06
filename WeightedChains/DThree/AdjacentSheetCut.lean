import WeightedChains.DThree.MonotoneTransfers
import WeightedChains.DThree.BitGridReplayRows

/-! Adjacent phases admit a high-bit cut which can beat both participating
residues. The central maximum is a separate cardinality bound. -/

namespace WeightedChains.DThree.AdjacentSheetCut

open WeightedChains.Cube WeightedChains.DThree.Eventual
open HighDigits Finset
open SquareTenRows (rowSum rowSum_eq)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem high_mono {n : ℕ} {x y : Word n} (h : x ≤ y) : high x ≤ high y :=
  sum_le_sum (fun i _ ↦ Nat.div_le_div_right (show (x i).val ≤ (y i).val from h i))

/-- On two increasing lifted phases the high-bit count minus k times the
sheet number is nondecreasing along every conflict, oriented by phase. -/
theorem monotone_on_conflict {n k : ℕ} {x y : Word n} (comp : x ≤ y ∨ y ≤ x)
    (near : hammingDistance x y ≤ k) {s i j g : ℤ} (hg : 0 < g)
    (hx : (rank x : ℤ) = s + (3*(k:ℤ)+1)*i)
    (hy : (rank y : ℤ) = s+g + (3*(k:ℤ)+1)*j) :
    MonotoneTransfers.height k i x ≤ MonotoneTransfers.height k j y := by
  unfold MonotoneTransfers.height
  have hk : (0:ℤ) ≤ k := by positivity
  have hm : 0 ≤ 3*(k:ℤ)+1 := by omega
  rcases comp with xy | yx
  · have hd := rank_sub_le_hammingDistance_mul x y xy
    have hr := rank_mono xy
    have dr : (rank y : ℤ) - rank x ≤ 3*(k:ℤ) := by omega
    have ji : j ≤ i := by
      by_contra! no
      have hh := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) hm
      nlinarith only [hh,hx,hy,dr,hg]
    have h := high_mono xy
    have mult := mul_le_mul_of_nonneg_left ji hk
    omega
  · have hr := rank_mono yx
    have ji : j+1 ≤ i := by
      by_contra! no
      have hh := mul_le_mul_of_nonneg_left (show i ≤ j by omega) hm
      have rr : (rank y : ℤ) ≤ rank x := by exact_mod_cast hr
      linarith only [hh,hx,hy,rr,hg]
    have h := high_le_add_distance y x
    rw [hammingDistance_comm] at h
    have hh := mul_le_mul_of_nonneg_left ji hk
    rw [mul_add,mul_one] at hh
    omega

/-- The two complementary cuts at sheet height 20, on ranks 60 and
61 modulo 31. Both tests are written using natural numbers. -/
def selected (r u : ℕ) : Bool :=
  ((r % 31 == 29) && (10*r+20 ≤ 31*u)) ||
    ((r % 31 == 30) && (31*u < 10*r+10))

noncomputable def mixed : Finset (Word 30) := univ.filter (fun x ↦ selected (rank x) (high x))

private theorem alternatives {x : Word 30} (hx : x ∈ mixed) :
    (rank x % 31 = 29 ∧ 10*rank x+20 ≤ 31*high x) ∨
    (rank x % 31 = 30 ∧ 31*high x < 10*rank x+10) := by
  have h := (mem_filter.mp hx).2
  simp only [selected,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨r,a⟩ | ⟨r,a⟩
  · exact Or.inl ⟨r,by simpa using a⟩
  · exact Or.inr ⟨r,by simpa using a⟩

theorem separated : KSeparated (mixed : Set (Word 30)) 10 := by
  intro x y hx hy xy ne
  by_contra! hd
  have dr := rank_sub_le_hammingDistance_mul x y xy
  have hr := rank_mono xy
  have hh := high_mono xy
  have hi := high_le_add_distance x y
  have eqrank : rank x ≠ rank y := (rank_strictMono xy ne).ne
  rcases alternatives hx with hx | hx <;> rcases alternatives hy with hy | hy <;> omega

private def size (p : ℕ → ℕ → Bool) :=
  rowSum (fun i ↦ BitGridReplay.chooseFast 30 i *
    rowSum (fun j ↦ BitGridReplay.chooseFast 30 j * (if p (i+2*j) j then 1 else 0)) 31) 31

private theorem size_eq (p : ℕ → ℕ → Bool) :
    (univ.filter (fun x : Word 30 ↦ p (rank x) (high x))).card = size p := by
  rw [card_filter]
  have e := bit_count 30 (fun r h ↦ if p r h then 1 else 0)
  convert e using 1
  simp only [size,rowSum_eq,BitGridReplay.chooseFast_eq]
  rfl

private theorem size_phase (s : ℕ) :
    (family 30 10 (s : Phase 10)).card = size (fun r _ ↦ r%31 == s%31) := by
  have ids : family 30 10 (s : Phase 10) = univ.filter (fun x : Word 30 ↦ (rank x)%31 == s%31) := by
    ext x
    simp only [mem_family,mem_filter,mem_univ,true_and,beq_iff_eq,phase,ZMod.natCast_eq_natCast_iff]
    rfl
  rw [ids]
  exact size_eq (fun r _ ↦ r%31 == s%31)

/-- On these two equally wide phases this separated family exceeds either whole side. -/
theorem counts :
    mixed.card = 6461560694874557 ∧
    (family 30 10 (29 : Phase 10)).card = 6149083696313776 ∧
    (family 30 10 (30 : Phase 10)).card = 6149083696313776 := by
  change (univ.filter (fun x : Word 30 ↦ selected (rank x) (high x))).card = _ ∧ _
  change _ ∧ (family 30 10 ((29:ℕ) : Phase 10)).card = _ ∧ (family 30 10 ((30:ℕ) : Phase 10)).card = _
  rw [size_eq,size_phase 29,size_phase 30]
  exact ⟨rfl,rfl,rfl⟩

end WeightedChains.DThree.AdjacentSheetCut
