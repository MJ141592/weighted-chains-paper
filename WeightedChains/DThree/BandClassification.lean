import WeightedChains.DThree.SerialBudget
import WeightedChains.DThree.Eventual.Main

/-!
# Classification from certificates on subintervals

The endpoints in this reduction can be any list of rank residues.
At length two, positive weight on every conflict between the two
residues forces a maximum family to hit every full test, so no
additional connectivity proof or explicit classification is needed.
-/

namespace WeightedChains.DThree.BandTransport

open Finset WeightedChains.Cube WeightedChains.DThree.Eventual
open WeightedChains.DThree.TriangleCoupling (WordConflict)

noncomputable section
variable {n k D : ℕ}

/-- Membership in one of the specified residues, including both endpoints. -/
def Window (r : ℕ → Phase k) (a b : ℕ) (x : Word n) : Prop :=
  ∃ j, a ≤ j ∧ j ≤ b ∧ phase k x = r j

/-- On each adjacent pair a transport can be given directly on labelled
edges. A positive amount has to be reserved for each conflict edge. -/
structure Pair (n : ℕ) (u v : Phase k) (m : ℕ) where
  w : Word n × Word n → ℝ
  pos : ∀ e, 0 ≤ w e
  sides : ∀ e, 0 < w e → WordConflict k e.1 e.2
  full : ∀ x y, phase k x = u → phase k y = v → WordConflict k x y → 0 < w (x,y)
  cost : ∑ e, w e ≤ (m : ℝ)
  cover : ∀ x, phase k x = u ∨ phase k x = v →
    1 ≤ ∑ e, w e * ((if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0))

theorem Pair.hits {u v : Phase k} {m : ℕ} (P : Pair n u v m) (diff : u ≠ v)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (support : ∀ x ∈ B, phase k x = u ∨ phase k x = v) (size : m ≤ B.card) :
    Hits k B := by
  let collected (e : Word n × Word n) :=
    ∑ x ∈ B, P.w e * ((if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0))
  have eval (e) : collected e =
      P.w e * ((if e.1 ∈ B then 1 else 0) + (if e.2 ∈ B then 1 else 0)) := by
    simp [collected,← mul_sum,sum_add_distrib]
  have small (e) : collected e ≤ P.w e := by
    rw [eval]
    by_cases hp : 0 < P.w e
    · have miss : e.1 ∈ B → e.2 ∉ B := by
        intro h₁ h₂
        obtain ⟨ne,le|ge,near⟩ := P.sides e hp
        · exact near.not_gt (sep h₁ h₂ le ne)
        · rw [hammingDistance_comm] at near
          exact near.not_gt (sep h₂ h₁ ge ne.symm)
      split_ifs <;> first | contradiction | simp_all only [not_true_eq_false, imp_false,
        add_zero, zero_add, mul_one, mul_zero, hp.le] <;> grind
    · simp [le_antisymm (not_lt.mp hp) (P.pos e)]
  have large : ∑ e, P.w e ≤ ∑ e, collected e := by
    have paid := sum_le_sum (s := B) (fun x hx ↦ P.cover x (support x hx))
    rw [sum_comm] at paid
    simp only [sum_const,nsmul_eq_mul,mul_one] at paid
    exact P.cost.trans ((Nat.cast_le.mpr size).trans paid)
  intro T hT
  obtain ⟨x,xt,xu⟩ := hT.phase_exists u
  obtain ⟨y,yt,yv⟩ := hT.phase_exists v
  have ne : x ≠ y := by rintro rfl; exact diff (xu.symm.trans yv)
  have positive := P.full x y xu yv ⟨ne,hT.2 x xt y yt⟩
  refine le_antisymm (hT.card_separated sep) (card_pos.mpr ?_)
  by_cases hx : x ∈ B
  · exact ⟨x,mem_filter.mpr ⟨xt,hx⟩⟩
  by_cases hy : y ∈ B
  · exact ⟨y,mem_filter.mpr ⟨yt,hy⟩⟩
  have strict : collected (x,y) < P.w (x,y) := by simpa [eval,hx,hy]
  exact (large.not_gt (sum_lt_sum (fun e _ ↦ small e) ⟨(x,y),mem_univ _,strict⟩)).elim

/-- The analytic part of the argument supplies these finite tables.
Different subintervals can use different index sets and weights. -/
def Prunes (n : ℕ) (r : ℕ → Phase k) (a b m : ℕ) : Prop :=
  ∃ (ι τ : Type) (_ : Fintype ι) (_ : Fintype τ)
    (T : Tables n k (b-a) ι τ), Invariant T.load ∧
    (∑ x, T.mass (b-a) x) ≤ (m : ℝ) ∧
    (∀ x, Window r a b x → 1 ≤ T.load x) ∧
    ((∀ x, phase k x = r a → 1 < T.load x) ∨
     (∀ x, phase k x = r b → 1 < T.load x))

/-- The exact extremal conclusion from the local flow conditions, for
arbitrary labelled families. The window need not be centered. -/
theorem classification (hk : 2 ≤ k) (hn : k < n) (short : D ≤ k)
    (r : ℕ → Phase k) (diff : ∀ i < D, r i ≠ r (i+1))
    (pairs : ∀ i < D, Nonempty (Pair n (r i) (r (i+1)) (lowerResidueFinset n 3 k).card))
    (tables : ∀ a b, a+2 ≤ b → b ≤ D → Prunes n r a b (lowerResidueFinset n 3 k).card)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (support : ∀ x ∈ B, Window r 0 D x) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  apply cardinality_and_uniqueness_of_residues hk (by omega)
  intro largest
  have size := largest (lowerMiddleRank n 3)
  rw [family_lower] at size
  suffices ∀ d a, a+d ≤ D → (∀ x ∈ B, Window r a (a+d) x) → ∃ u, B = family n k u by
    exact this D 0 (by omega) (by simpa using support)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a fit sub
    by_cases zero : d = 0
    · refine ⟨r a,eq_of_subset_of_card_le ?_ (largest _)⟩
      intro x hx
      obtain ⟨j,lo,hi,h⟩ := sub x hx
      exact mem_family.mpr (by rwa [show j = a by omega] at h)
    by_cases one : d = 1
    · have ha : a < D := by omega
      obtain ⟨P⟩ := pairs a ha
      apply Hits.eq_global_family hk hn
      apply P.hits (diff a ha) sep _ size
      intro x hx
      obtain ⟨j,lo,hi,h⟩ := sub x hx
      rcases (show j = a ∨ j = a+1 by omega) with rfl|rfl
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨ι,τ,fi,ft,T,symm,cost,cover,higher⟩ := tables a (a+d) (by omega) fit
    obtain ⟨le,sat⟩ := T.card_and_exclusion (by omega) (by omega) sep symm cost
      (fun x hx ↦ cover x (sub x hx))
    have tight := sat (le_antisymm le size)
    rcases higher with left|right
    · apply ih (d-1) (by omega) (a+1) (by omega)
      intro x hx
      obtain ⟨j,lo,hi,h⟩ := sub x hx
      have ne : j ≠ a := by rintro rfl; exact (left x h).ne (tight x hx).symm
      exact ⟨j,by omega,by omega,h⟩
    · apply ih (d-1) (by omega) a (by omega)
      intro x hx
      obtain ⟨j,lo,hi,h⟩ := sub x hx
      have ne : j ≠ a+d := by rintro rfl; exact (right x h).ne (tight x hx).symm
      exact ⟨j,by omega,by omega,h⟩

/-- A hole estimate at each scale forces a different occupied phase
between each pair of successive scales. The estimates can be given
directly on labelled cardinalities. -/
theorem many_phases {B : Finset (Word n)} {m : ℕ} (large : m ≤ B.card)
    (radius : Phase k → ℝ) (δ : ℕ → ℝ) (fall : Antitone δ)
    (far : ∃ x ∈ B, δ 0 ≤ radius (phase k x))
    (holes : ∀ i < D, ∃ g : ℝ, 0 < g ∧
      (((B.filter fun x ↦ radius (phase k x) < δ (i+1)).card : ℝ) +
       (1+g) * ((B.filter fun x ↦ δ i ≤ radius (phase k x)).card : ℝ) ≤ m)) :
    D + 1 ≤ (B.image (phase k)).card := by
  classical
  obtain ⟨x,hx,hfar⟩ := far
  have between (i : ℕ) (hi : i ∈ range D) :
      ∃ u ∈ B.image (phase k), δ (i+1) ≤ radius u ∧ radius u < δ i := by
    obtain ⟨g,pos,bound⟩ := holes i (mem_range.mp hi)
    let near := B.filter fun y ↦ radius (phase k y) < δ (i+1)
    let outer := B.filter fun y ↦ δ i ≤ radius (phase k y)
    have nonempty : 0 < outer.card := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hx,(fall (Nat.zero_le i)).trans hfar⟩⟩
    by_contra! miss
    have cov : B ⊆ near ∪ outer := by
      intro y hy
      apply mem_union.mpr
      rcases lt_or_ge (radius (phase k y)) (δ (i+1)) with h|h
      · exact Or.inl (mem_filter.mpr ⟨hy,h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hy,miss _ (mem_image_of_mem _ hy) h⟩)
    have low : (m : ℝ) ≤ near.card + (outer.card : ℝ) := by
      exact_mod_cast large.trans ((card_le_card cov).trans (card_union_le _ _))
    change (near.card : ℝ) + (1+g) * (outer.card : ℝ) ≤ m at bound
    have extra := mul_pos pos (show (0 : ℝ) < outer.card by exact_mod_cast nonempty)
    linarith
  choose! u hu using between
  have inj : Set.InjOn u (range D) := by
    have ne (i j : ℕ) (hi : i ∈ range D) (hj : j ∈ range D) (h : i < j) : u i ≠ u j := by
      intro e
      have lt := (hu j hj).2.2.trans_le (fall (show i+1 ≤ j from h))
      exact lt.not_ge (e ▸ (hu i hi).2.1)
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (ne i j hi hj lt eq).elim
    · rfl
    · exact (ne j i hj hi gt eq.symm).elim
  have sub : (range D).image u ⊆ (B.image (phase k)).erase (phase k x) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    refine mem_erase.mpr ⟨?_,(hu i hi).1⟩
    intro eq
    have lt := (hu i hi).2.2.trans_le (fall (Nat.zero_le i))
    rw [eq] at lt
    exact lt.not_ge hfar
  have h := card_le_card sub
  have hpos := card_pos.mpr (show (B.image (phase k)).Nonempty from
    ⟨_,mem_image_of_mem _ hx⟩)
  rw [card_image_of_injOn inj,card_range,card_erase_of_mem (mem_image_of_mem _ hx)] at h
  omega

/-- Logarithms of the reciprocal radii. One step replaces δ by
exp(-b) * δ^3 / (1+log(1/δ)). -/
def nextScale (b x : ℝ) : ℝ := 3*x + Real.log (1+x) + b

def scale (b x : ℝ) : ℕ → ℝ
  | 0 => x
  | i+1 => nextScale b (scale b x i)

theorem scale_mono {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    Monotone (scale b x) := by
  have step (t : ℝ) (ht : 0 ≤ t) : t ≤ nextScale b t := by
    unfold nextScale
    linarith [Real.log_nonneg (show 1 ≤ 1+t by linarith)]
  have pos (i : ℕ) : 0 ≤ scale b x i := by
    induction i with
    | zero => exact hx
    | succ i ih => exact ih.trans (step _ ih)
  exact monotone_nat_of_le_succ (fun i ↦ step _ (pos i))

/-- The additive logarithm in the recurrence changes the constant,
while the exponential base stays three. -/
theorem scale_upper {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (i : ℕ) :
    scale b x i ≤ (2*x+2*b+2) * 3^i := by
  let C := x+2*b+2
  have hc : 2 ≤ C := by unfold C; linarith
  have cpos : 0 ≤ C := by linarith
  have aux (j : ℕ) : scale b x j + C * (j+1 : ℝ) ≤ (x+C) * 3^j := by
    induction j with
    | zero => simp [scale]
    | succ j ih =>
      have hpos : 0 ≤ scale b x j := hx.trans (scale_mono hb hx (Nat.zero_le j))
      have hp : 1 ≤ (3 : ℝ)^j := one_le_pow₀ (by norm_num)
      have hlog : Real.log (1+scale b x j) ≤ Real.log (1+x+C) + j * Real.log 3 := by
        rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
        apply Real.log_le_log (by positivity)
        linarith [show 0 ≤ C * (j+1 : ℝ) by positivity]
      have base : Real.log (1+x+C) ≤ (1+x+C)/2 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (1+x+C)/2 by positivity)
        rw [Real.log_div (by positivity) (by norm_num)] at h
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      have err : Real.log (1+scale b x j) + b ≤ C + 2 * j * C := by
        have lin := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)) (Nat.cast_nonneg (α := ℝ) j)
        have diff : (1+x+C)/2 + b ≤ C := by unfold C; linarith
        linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) j)]
      rw [scale, nextScale, Nat.cast_succ, pow_succ]
      linarith
  have h := aux i
  rw [show 2*x+2*b+2 = x+C by unfold C; ring]
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

/-- The finite numerical version of the log-log bound. Given the
hole estimates through reciprocal log radius L, every additional
factor of three in L forces another occupied residue. -/
theorem many_phases_of_holes {B : Finset (Word n)} {m : ℕ} (large : m ≤ B.card)
    (radius : Phase k → ℝ) {b x L : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (far : ∃ y ∈ B, Real.exp (-x) ≤ radius (phase k y))
    (holes : ∀ t : ℝ, x ≤ t → t ≤ L → ∃ g : ℝ, 0 < g ∧
      (((B.filter fun y ↦ radius (phase k y) < Real.exp (-nextScale b t)).card : ℝ) +
       (1+g) * ((B.filter fun y ↦ Real.exp (-t) ≤ radius (phase k y)).card : ℝ) ≤ m))
    (limit : (2*x+2*b+2) * 3^D ≤ L) :
    D + 1 ≤ (B.image (phase k)).card := by
  have mono := scale_mono hb hx
  apply many_phases large radius (fun j ↦ Real.exp (-scale b x j)) _ far
  · intro i hi
    apply holes (scale b x i) (mono (Nat.zero_le i))
    exact ((mono hi.le).trans (scale_upper hb hx D)).trans limit
  · intro i j hij
    exact Real.exp_le_exp.mpr (neg_le_neg (mono hij))

/-- Finite data at one pair of radii. The credit bound is per path
and can be checked on the representatives of that path. The tests
are allowed to depend on the scale. -/
def GapTables (n : ℕ) (radius : Phase k → ℝ) (b t : ℝ) (m : ℕ) : Prop :=
  ∃ (d : ℕ) (ι τ : Type) (_ : Fintype ι) (_ : Fintype τ)
    (T : Tables n k d ι τ) (credit : τ → Word n → ℝ) (g : ℝ),
    0 < d ∧ d ≤ k ∧ 0 < g ∧ (∑ y, T.mass d y) ≤ (m : ℝ) ∧
    Invariant (fun y ↦ T.load y + ∑ i, credit i y) ∧
    (∀ y, (if radius (phase k y) < Real.exp (-nextScale b t) then (1:ℝ) else 0) +
      (if Real.exp (-t) ≤ radius (phase k y) then 1+g else 0) ≤
        T.load y + ∑ i, credit i y) ∧
    (∀ (B : Finset (Word n)), KSeparated (B : Set (Word n)) k →
      ∀ i, ∑ y, credit i y * avg B y ≤ T.price i * T.hole B i)

/-- Central classification for a family on at most r residues, wherever
they lie, assuming the local certificates in the two constructions.
The analytic existence of these certificates is a separate question. -/
theorem sparse_classification (hk : 2 ≤ k) (hn : k < n) (short : D ≤ k)
    (u : ℕ → Phase k) (diff : ∀ i < D, u i ≠ u (i+1))
    (pairs : ∀ i < D, Nonempty (Pair n (u i) (u (i+1)) (lowerResidueFinset n 3 k).card))
    (tables : ∀ a c, a+2 ≤ c → c ≤ D → Prunes n u a c (lowerResidueFinset n 3 k).card)
    (radius : Phase k → ℝ) {b x L : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (inner : ∀ y : Word n, radius (phase k y) < Real.exp (-x) → Window u 0 D y)
    (gaps : ∀ t : ℝ, x ≤ t → t ≤ L → GapTables n radius b t (lowerResidueFinset n 3 k).card)
    {r : ℕ} (limit : (2*x+2*b+2) * 3^r ≤ L)
    {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (few : (B.image (phase k)).card ≤ r) :
    B.card ≤ (lowerResidueFinset n 3 k).card ∧
      (B.card = (lowerResidueFinset n 3 k).card ↔
        B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k) := by
  by_cases support : ∀ y ∈ B, Window u 0 D y
  · exact classification hk hn short u diff pairs tables sep support
  push Not at support
  obtain ⟨y,hy,out⟩ := support
  apply cardinality_and_uniqueness_of_residues hk (by omega)
  intro largest
  have size := largest (lowerMiddleRank n 3)
  rw [family_lower] at size
  have far : ∃ z ∈ B, Real.exp (-x) ≤ radius (phase k z) :=
    ⟨y,hy,le_of_not_gt (fun h ↦ out (inner y h))⟩
  exfalso
  apply Nat.not_succ_le_self r
  refine le_trans (many_phases_of_holes size radius hb hx far ?_ limit) few
  intro t lo hi
  obtain ⟨d,ι,τ,fi,ft,T,credit,g,pos,small,gpos,cost,symm,cover,local_bound⟩ := gaps t lo hi
  refine ⟨g,gpos,le_trans ?_ cost⟩
  exact T.hole_inequality pos small sep credit (local_bound B sep) symm
    (fun z ↦ radius (phase k z) < Real.exp (-nextScale b t))
    (fun z ↦ Real.exp (-t) ≤ radius (phase k z)) g (fun z _ ↦ cover z)

end
end WeightedChains.DThree.BandTransport
