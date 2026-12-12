import WeightedChains.DThree.SquareCover

/-!
# A bound without the classification of equality in the central band

Each background used for ordinary transport contributes to three consecutive
phases. Give it a bonus unless one of the three phases is a peak. This
does not change the mass at the peaks. At most six consecutive phases can
receive any unbonused contributions. The argument is valid for both
orientations of the transport and needs no lower bound on the digit counts.
-/

namespace WeightedChains.DThree.SquareCover
open WeightedChains.Cube Eventual Finset
noncomputable section
variable {n k : ℕ}

def core (n k : ℕ) : Finset (Phase k) :=
  (range 6).image (fun j : ℕ ↦ (lowerMiddleRank n 3 : Phase k) + (j:Phase k) - 2)

theorem core_card (n k : ℕ) : (core n k).card ≤ 6 :=
  card_image_le.trans (by simp)

def Peak (n : ℕ) (r : Phase k) : Prop :=
  r = (lowerMiddleRank n 3 : Phase k) ∨ r = (upperMiddleRank n 3 : Phase k)

/-- A ray is indexed by its lowest receiving rank. Reversing the digits
reverses the index of the receiving rank within this triple. -/
def bonus (n : ℕ) (τ : ℝ) (r : Phase k) : ℝ := by
  classical
  exact if ∃ j : Fin 3, Peak n (r + (j.val : Phase k)) then 0 else τ

/-- A normalized mix may put weight zero on missing digits. -/
def extra (n : ℕ) (τ : ℝ) (r : Phase k) (w : Fin 3 → ℝ) : ℝ :=
  ∑ i, w i * bonus n τ (r - (i.val : Phase k))

theorem extra_peak {τ : ℝ} {r : Phase k} (h : Peak n r) (w : Fin 3 → ℝ) :
    extra n τ r w = 0 := by
  apply sum_eq_zero
  intro i _
  have eq : ∃ j : Fin 3, Peak n (r - (i.val : Phase k) + (j.val : Phase k)) :=
    ⟨i,by simpa⟩
  simp [bonus,eq]

theorem extra_range {τ : ℝ} (pos : 0 ≤ τ) (n : ℕ) (r : Phase k)
    {w : Fin 3 → ℝ} (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    0 ≤ extra n τ r w ∧ extra n τ r w ≤ τ := by
  have bounds (b : Phase k) : 0 ≤ bonus n τ b ∧ bonus n τ b ≤ τ := by
    unfold bonus; split <;> exact ⟨by linarith,by linarith⟩
  refine ⟨sum_nonneg fun i _ ↦ mul_nonneg (nn i) (bounds _).1,?_⟩
  calc
    _ ≤ ∑ i, w i * τ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (bounds _).2 (nn i)
    _ = τ := by rw [←sum_mul,total,one_mul]

private theorem near {r : Phase k} (i j : Fin 3)
    (e : Peak n (r - (i.val : Phase k) + (j.val : Phase k))) : r ∈ core n k := by
  obtain ⟨t,ht,he⟩ : ∃ t : ℕ, t ≤ 1 ∧
      r - (i.val : Phase k) + (j.val : Phase k) = (lowerMiddleRank n 3 : Phase k) + t := by
    rcases e with h|h
    · exact ⟨0,by omega,by simpa⟩
    · refine ⟨upperMiddleRank n 3 - lowerMiddleRank n 3,?_,?_⟩
      · unfold upperMiddleRank lowerMiddleRank; omega
      rw [h,←Nat.cast_add]
      congr 1
      unfold upperMiddleRank lowerMiddleRank
      omega
  apply mem_image.mpr
  refine ⟨t+i.val+2-j.val,mem_range.mpr (by omega),?_⟩
  rw [Nat.cast_sub (by omega : j.val ≤ t+i.val+2)]
  push_cast
  linear_combination -he

theorem extra_outside {τ : ℝ} {r : Phase k} (h : r ∉ core n k)
    {w : Fin 3 → ℝ} (total : ∑ i, w i = 1) : extra n τ r w = τ := by
  have same (i : Fin 3) : bonus n τ (r - (i.val : Phase k)) = τ := by
    unfold bonus
    exact if_neg fun ⟨j,hj⟩ ↦ h (near i j hj)
  unfold extra
  simp only [same,←sum_mul,total,one_mul]

/-- The three list measures and residual inequalities from the manuscript.
These hypotheses ask only for the global cover. No flow on a subinterval,
uniqueness assertion or estimate about selected families is assumed. -/
structure Cover (n k : ℕ) where
  G : Measure n k
  S : Measure n k
  L : Measure n k
  inner : Word n → Prop
  mid : Word n → Prop
  bulk : Word n → Prop
  ρ : ℝ
  τ : ℝ
  pos : 0 < τ
  C : Word n → ℝ
  cost : G.cost + S.cost + L.cost ≤ (lowerResidueFinset n 3 k).card
  nonneg : ∀ x, 0 ≤ G.load x ∧ 0 ≤ S.load x ∧ 0 ≤ L.load x
  inside : ∀ x, inner x → 1 ≤ C x ∧ 1-ρ-G.load x / C x ≤ S.load x ∧
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ρ + extra n τ (phase k x) w ≤ L.load x
  gaussian : ∀ x, ¬inner x → bulk x → 1 < G.load x
  long : ∀ x, ¬inner x → mid x → ¬bulk x → 2 ≤ L.load x
  reserved : ∀ x, ¬mid x → ¬bulk x → 2 ≤ S.load x

theorem Cover.total (T : Cover n k) (x : Word n) :
    1 ≤ T.G.load x + T.S.load x + T.L.load x ∧
    (T.G.load x + T.S.load x + T.L.load x ≤ 1 → phase k x ∈ core n k) := by
  have h := combine (T.nonneg x) (inner := T.inner x) (fun hi ↦ by
    obtain ⟨ratio,hs,w,nn,total,hl⟩ := T.inside x hi
    have := (extra_range T.pos.le n (phase k x) nn total).1
    exact ⟨ratio,hs,by linarith⟩) (T.gaussian x) (T.long x) (T.reserved x)
  refine ⟨h.1,fun hle ↦ ?_⟩
  obtain ⟨ratio,hs,w,_,total,hl⟩ := T.inside x (h.2 hle)
  by_contra far
  rw [extra_outside far total] at hl
  linarith [div_le_self (T.nonneg x).1 ratio,T.pos]

theorem Cover.support (T : Cover n k) {B : Finset (Word n)}
    (sep : KSeparated (B : Set (Word n)) k) (large : (lowerResidueFinset n 3 k).card ≤ B.card) :
    B.image (phase k) ⊆ core n k := by
  have spend := (add_le_add (add_le_add (T.G.bound sep) (T.S.bound sep)) (T.L.bound sep)).trans T.cost
  intro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  apply (T.total x).2
  by_contra! h
  have fail := sum_lt_sum (s := B) (fun x _ ↦ (T.total x).1) ⟨x,hx,h⟩
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at fail
  exact (fail.trans_le spend).not_ge (Nat.cast_le.mpr large)

theorem six_of_cover (T : Cover (k^2) k) {B : Finset (Word (k^2))} (h : Largest k B) :
    (B.image (phase k)).card ≤ 6 := by
  have large := h.2 (lowerResidueFinset (k^2) 3 k) (fun hx hy ↦
    lowerResidueFamily_kSeparated _ _ _ (mem_lowerResidueFinset_iff.mp hx)
      (mem_lowerResidueFinset_iff.mp hy))
  exact (card_le_card (T.support h.1 large)).trans (core_card _ _)

theorem bounded_of_eventual_covers
    (covers : ∃ N : ℕ, ∀ k ≥ N, Nonempty (Cover (k^2) k)) :
    ∃ C : ℕ, ∀ k : ℕ, ∀ B : Finset (Word (k^2)), Largest k B →
      (B.image (phase k)).card ≤ C := by
  obtain ⟨N,hN⟩ := covers
  refine ⟨max 6 (3*N+1),fun k B h ↦ ?_⟩
  by_cases big : N ≤ k
  · exact (six_of_cover (hN k big).some h).trans (le_max_left _ _)
  have le := card_le_univ (B.image (phase k))
  rw [ZMod.card] at le
  omega

end
end WeightedChains.DThree.SquareCover
