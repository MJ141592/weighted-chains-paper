import WeightedChains.DThree.SerialReset
import WeightedChains.DThree.Diagonal.OrbitAverage

/-!
# A finite transport criterion on a band

A real flow on digit counts can be checked one step at a time after reserving
the paths through resets. Only the two marginals of each remaining ordinary
edge table have to be supplied. A potential records whether a selected word
has already been passed, so the proof needs no decomposition of a real flow
into paths. All tests apply to arbitrary labelled families.
-/

namespace WeightedChains.DThree.BandTransport

open Finset WeightedChains.Cube WeightedChains.DThree.Eventual
open WeightedChains.DThree.Diagonal (Perm rotate orbitSum marks orbitSum_same_type rotate_distance)
open WeightedChains.DThree.TriangleCoupling (WordConflict)

noncomputable section

variable {n k D : ℕ} {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- We specify a measure on types by giving the weight of each labelled
word. An edge can be represented by any simultaneous ordering of its digits. -/
def Invariant (f : Word n → ℝ) : Prop :=
  ∀ x y, typeOf x = typeOf y → f x = f y

/-- Mass occupied by a set after a uniform coordinate permutation. -/
def avg (B : Finset (Word n)) (x : Word n) : ℝ :=
  (orbitSum B x : ℝ) / (Fintype.card (Perm n) : ℝ)

theorem inv_avg (B : Finset (Word n)) : Invariant (avg B) := by
  intro x y h
  rw [avg, avg, orbitSum_same_type B (congrFun h)]

private theorem pos_perm (n : ℕ) : (0 : ℝ) < Fintype.card (Perm n) := by positivity

private theorem avg_le (B : Finset (Word n)) (x : Word n) : avg B x ≤ 1 := by
  rw [avg, div_le_iff₀ (pos_perm n), one_mul]
  have h : orbitSum B x ≤ ∑ _ : Perm n, 1 := by
    apply sum_le_sum
    intro p _
    unfold marks
    split <;> omega
  simpa using h

/-- The potential after j steps. -/
def reached (B : Finset (Word n)) (j : ℕ) : Finset (Word n) := by
  classical
  exact univ.filter fun y ↦ ∃ x ∈ B, x ≤ y ∧ rank y ≤ rank x + j

private theorem mem_reached {B : Finset (Word n)} {j : ℕ} {y : Word n} :
    y ∈ reached B j ↔ ∃ x ∈ B, x ≤ y ∧ rank y ≤ rank x + j := by
  classical
  simp [reached]

private theorem initial (B : Finset (Word n)) : reached B 0 = B := by
  ext y
  rw [mem_reached]
  refine ⟨?_, fun h ↦ ⟨y,h,le_rfl,by omega⟩⟩
  rintro ⟨x,hx,le,hr⟩
  by_cases eq : x = y
  · exact eq ▸ hx
  · have := rank_strictMono le eq
    omega

/-- On a unit edge, the earlier potential and a new selection at the
upper end are disjoint events. Both imply the later potential. -/
theorem step {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    {j : ℕ} (short : j < k) {u v : Word n}
    (le : u ≤ v) (unit : rank v = rank u + 1) :
    avg (reached B j) u + avg B v ≤ avg (reached B (j+1)) v := by
  have one (p : Perm n) :
      marks (reached B j) p u + marks B p v ≤ marks (reached B (j+1)) p v := by
    have rp (x : Word n) : rank (rotate p x) = rank x :=
      Equiv.sum_comp p (fun i ↦ (x i).val)
    by_cases hit : rotate p u ∈ reached B j
    · obtain ⟨x,hx,lo,hr⟩ := mem_reached.mp hit
      have up : x ≤ rotate p v := lo.trans (show rotate p u ≤ rotate p v from fun i ↦ le (p i))
      have hr' : rank (rotate p v) = rank (rotate p u) + 1 := by rw [rp,rp,unit]
      have hit' : rotate p v ∈ reached B (j+1) :=
        mem_reached.mpr ⟨x,hx,up,by omega⟩
      have miss : rotate p v ∉ B := by
        intro hv
        have ne : x ≠ rotate p v := by
          intro e
          exact (rank_mono (e ▸ lo : rotate p v ≤ rotate p u)).not_gt (by omega)
        have := sep hx hv up ne
        have := DThree.distance_le_rank_sub up
        omega
      simp [marks,hit,hit',miss]
    · by_cases hv : rotate p v ∈ B
      · have hit' : rotate p v ∈ reached B (j+1) :=
          mem_reached.mpr ⟨_,hv,le_rfl,by omega⟩
        simp [marks,hit,hv,hit']
      · simp [marks,hit,hv]
  rw [avg,avg,avg,← add_div]
  apply div_le_div_of_nonneg_right _ (pos_perm n).le
  have h := sum_le_sum (s := univ) (fun p _ ↦ one p)
  rw [sum_add_distrib] at h
  unfold orbitSum
  exact_mod_cast h

/-- One permutation suffices for all the sites of one clique. -/
theorem sum_conflicts {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (S : Finset ℕ) (path : ℕ → Word n)
    (clique : ∀ i ∈ S, ∀ j ∈ S, i < j → WordConflict k (path i) (path j)) :
    ∑ j ∈ S, avg B (path j) ≤ 1 := by
  have one (p : Perm n) : ∑ j ∈ S, marks B p (path j) ≤ 1 := by
    rw [show (∑ j ∈ S, marks B p (path j)) =
        (S.filter fun j ↦ rotate p (path j) ∈ B).card by
          simp only [marks,card_filter]]
    apply card_le_one.mpr
    suffices ∀ i ∈ S, ∀ j ∈ S, i < j → rotate p (path i) ∈ B →
        rotate p (path j) ∈ B → False by
      intro i hi j hj
      obtain ⟨ri,bi⟩ := mem_filter.mp hi
      obtain ⟨rj,bj⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (this i ri j rj lt bi bj).elim
      · exact eq
      · exact (this j rj i ri gt bj bi).elim
    intro i hi j hj lt bi bj
    obtain ⟨ne,le|ge,dist⟩ := clique i hi j hj lt
    · have far := sep bi bj (fun r ↦ le (p r)) (fun h ↦ ne ((rotate p).injective h))
      rw [rotate_distance] at far
      omega
    · have far := sep bj bi (fun r ↦ ge (p r)) (fun h ↦ ne ((rotate p).injective h.symm))
      rw [rotate_distance,hammingDistance_comm] at far
      omega
  simp only [avg, ← sum_div, div_le_iff₀ (pos_perm n), one_mul]
  have h := sum_le_sum (s := univ) (fun p _ ↦ one p)
  rw [sum_comm] at h
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at h
  unfold orbitSum
  exact_mod_cast h

/-- A chain covering several distant types pays only their largest
price. The order of the indices need not be the order of the ranks. -/
theorem group_bound {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (near far : Finset ℕ) (disj : Disjoint near far) (path : ℕ → Word n)
    (clique : ∀ i ∈ near ∪ far, ∀ j ∈ near ∪ far, i < j → WordConflict k (path i) (path j))
    (w : ℕ → ℝ) {price : ℝ} (paid : 0 ≤ price) (budget : ∀ i ∈ far, w i ≤ price) :
    ∑ i ∈ far, w i * avg B (path i) ≤ price * (1 - ∑ j ∈ near, avg B (path j)) := by
  have h := sum_conflicts sep _ _ clique
  rw [sum_union disj] at h
  calc
    _ ≤ ∑ i ∈ far, price * avg B (path i) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (budget i hi) (by unfold avg; positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith) paid

/-- Residual ordinary tables and paths reserved for the resets. All
equations of measures are tested on functions of the four counts. -/
structure Tables (n k D : ℕ) (ι τ : Type*) [Fintype ι] [Fintype τ] where
  price : τ → ℝ
  path : τ → ℕ → Word n
  mass : ℕ → Word n → ℝ
  flow : ℕ → ι → ℝ
  src : ℕ → ι → Word n
  dst : ℕ → ι → Word n
  paid : ∀ t, 0 ≤ price t
  clique : ∀ t i j, i < j → j ≤ D → WordConflict k (path t i) (path t j)
  nonneg : ∀ j < D, ∀ e, 0 ≤ flow j e
  unit : ∀ j < D, ∀ e, src j e ≤ dst j e ∧ rank (dst j e) = rank (src j e) + 1
  positive : ∀ j ≤ D, ∀ x, 0 ≤ mass j x
  left : ∀ j < D, ∀ f, Invariant f →
    ∑ x, mass j x * f x = (∑ t, price t * f (path t j)) + ∑ e, flow j e * f (src j e)
  right : ∀ j < D, ∀ f, Invariant f →
    ∑ x, mass (j+1) x * f x =
      (∑ t, price t * f (path t (j+1))) + ∑ e, flow j e * f (dst j e)

namespace Tables

variable (T : Tables n k D ι τ)

def residual (j : ℕ) (f : Word n → ℝ) : ℝ :=
  (∑ x, T.mass j x * f x) - ∑ t, T.price t * f (T.path t j)

private theorem cumulative (short : D ≤ k) {B : Finset (Word n)}
    (sep : KSeparated (B : Set (Word n)) k) (j : ℕ) (hj : j ≤ D) :
    ∑ i ∈ range (j+1), T.residual i (avg B) ≤ T.residual j (avg (reached B j)) := by
  induction j with
  | zero => simp [initial]
  | succ j ih =>
    rw [sum_range_succ]
    apply le_trans (add_le_add_left (ih (by omega)) _)
    have h : j < D := hj
    simp only [residual, T.left j h _ (inv_avg _), T.right j h _ (inv_avg _),
      add_sub_cancel_left, ← sum_add_distrib, ← mul_add]
    apply sum_le_sum
    intro e _
    obtain ⟨le,unit⟩ := T.unit j h e
    exact mul_le_mul_of_nonneg_left (step sep (by omega) le unit) (T.nonneg j h e)

def load (x : Word n) : ℝ := ∑ j ∈ range (D+1), T.mass j x

/-- The probability that a common permutation sends none of this
path's sites into the family. -/
def hole (B : Finset (Word n)) (t : τ) : ℝ :=
  1 - ∑ j ∈ range (D+1), avg B (T.path t j)

theorem nonneg_hole {B : Finset (Word n)} (sep : KSeparated (B : Set (Word n)) k)
    (t : τ) : 0 ≤ T.hole B t := by
  apply sub_nonneg.mpr
  apply sum_conflicts sep
  exact fun i _ j hj lt ↦ T.clique t i j lt (Nat.le_of_lt_succ (mem_range.mp hj))

/-- Keep the full unused mass of the reserved paths. This permits
charging the distant sites in groups independently of the ordinary flow. -/
theorem weighted_with_holes (pos : 0 < D) (short : D ≤ k) {B : Finset (Word n)}
    (sep : KSeparated (B : Set (Word n)) k) :
    ∑ x, T.load x * avg B x + ∑ t, T.price t * T.hole B t ≤ ∑ x, T.mass D x := by
  have last : T.residual D (avg (reached B D)) ≤ T.residual D (fun _ ↦ 1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have hj : j < j+1 := Nat.lt_succ_self _
    unfold residual
    rw [T.right j hj _ (inv_avg _), T.right j hj _ (fun _ _ _ ↦ rfl),
      add_sub_cancel_left, add_sub_cancel_left]
    exact sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (avg_le _ _) (T.nonneg j hj e)
  have ordinary := (T.cumulative short sep D le_rfl).trans last
  simp only [residual, sum_sub_distrib, mul_one] at ordinary
  simp only [load, sum_mul, hole, mul_sub, mul_one, mul_sum, sum_sub_distrib]
  rw [sum_comm (s := univ) (t := range (D+1)) (f := fun x j ↦ T.mass j x * avg B x),
      sum_comm (s := univ) (t := range (D+1)) (f := fun t j ↦ T.price t * avg B (T.path t j))]
  linarith only [ordinary]

/-- The cost is the total mass of just the final layer. -/
theorem weighted (pos : 0 < D) (short : D ≤ k) {B : Finset (Word n)}
    (sep : KSeparated (B : Set (Word n)) k) :
    ∑ x, T.load x * avg B x ≤ ∑ x, T.mass D x := by
  apply le_trans _ (T.weighted_with_holes pos short sep)
  exact le_add_of_nonneg_right (sum_nonneg fun t _ ↦ mul_nonneg (T.paid t) (T.nonneg_hole sep t))

theorem sum_selected {f : Word n → ℝ} (B : Finset (Word n)) (symm : Invariant f) :
    ∑ x, f x * avg B x = ∑ x ∈ B, f x := by
  have each (p : Perm n) :
      ∑ x, f x * (marks B p x : ℝ) = ∑ x ∈ B, f x := by
    have h (x : Word n) : f x = f (rotate p x) := by
      apply symm
      ext i
      simp only [typeOf,card_filter]
      exact (Equiv.sum_comp p (fun j ↦ if x j = i then (1:ℕ) else 0)).symm
    calc
      _ = ∑ x, if rotate p x ∈ B then f (rotate p x) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : rotate p x ∈ B <;> simp [marks,hx,← h x]
      _ = _ := by
        rw [(rotate p).sum_comp (fun x ↦ if x ∈ B then f x else 0)]
        simp
  simp only [avg,orbitSum,Nat.cast_sum,mul_div_assoc',mul_sum,← sum_div]
  rw [sum_comm]
  simp only [each,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (pos_perm n).ne'

/-- Combine the credit assigned to each distant word with the near
marginals. The only comparisons between sites needed are local to a
single path. A reserved group can use 'group_bound' for its comparison. -/
theorem hole_inequality (pos : 0 < D) (short : D ≤ k) {B : Finset (Word n)}
    (sep : KSeparated (B : Set (Word n)) k) (credit : τ → Word n → ℝ)
    (local_bound : ∀ t, ∑ x, credit t x * avg B x ≤ T.price t * T.hole B t)
    (symm : Invariant (fun x ↦ T.load x + ∑ t, credit t x))
    (near far : Word n → Prop) [DecidablePred near] [DecidablePred far]
    (gain : ℝ)
    (covers : ∀ x ∈ B, (if near x then (1 : ℝ) else 0) + (if far x then 1+gain else 0)
      ≤ T.load x + ∑ t, credit t x) :
    ((B.filter near).card : ℝ) + (1+gain) * ((B.filter far).card : ℝ) ≤ ∑ x, T.mass D x := by
  have spent := T.weighted_with_holes pos short sep
  have extra := sum_le_sum (s := univ) fun t _ ↦ local_bound t
  rw [sum_comm] at extra
  have full := (add_le_add le_rfl extra).trans spent
  have pay := sum_le_sum covers
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, mul_comm _ (1+gain), ← sum_selected B symm] at pay
  simp only [add_mul, sum_add_distrib, sum_mul] at pay
  simpa only [add_mul] using pay.trans full

/-- This finite implication is independent of how the transports were
obtained. With strict coverage on a deficient endpoint the equality
family avoids that whole endpoint. -/
theorem card_and_exclusion (pos : 0 < D) (short : D ≤ k) {B : Finset (Word n)}
    (sep : KSeparated (B : Set (Word n)) k)
    (symm : Invariant T.load) {budget : ℕ} (cost : ∑ x, T.mass D x ≤ (budget : ℝ))
    (cover : ∀ x ∈ B, 1 ≤ T.load x) :
    B.card ≤ budget ∧ (B.card = budget → ∀ x ∈ B, T.load x = 1) := by
  have spent := (T.weighted pos short sep).trans cost
  rw [sum_selected B symm] at spent
  have bound := (sum_le_sum cover).trans spent
  simp only [sum_const,nsmul_eq_mul,mul_one] at bound
  refine ⟨by exact_mod_cast bound, ?_⟩
  intro eq x hx
  by_contra ne
  have strict := (sum_lt_sum cover ⟨x,hx,lt_of_le_of_ne (cover x hx) (Ne.symm ne)⟩).trans_le spent
  simp [eq] at strict

end Tables

end
end WeightedChains.DThree.BandTransport
