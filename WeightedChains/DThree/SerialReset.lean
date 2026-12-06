import WeightedChains.DThree.OrdinaryPathGluing

/-! Cyclic windows of a full serial chain. The first coordinate is filled
from zero to three, followed by the second, and so on. At the final rank
all coordinates can reset to zero in a single conflict edge. -/

namespace WeightedChains.DThree.SerialReset

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
open WeightedChains.DThree.TriangleCoupling

/-- The active word after `u` ordinary increments of a serial chain. -/
def active (k u : ℕ) : Word k :=
  fun p ↦ ⟨min 3 (u-3*p.val), by omega⟩

theorem rank_active (k u : ℕ) : rank (active k u) = min u (3*k) := by
  induction k with
  | zero => simp [rank, active]
  | succ k ih =>
    unfold rank at *
    rw [Fin.sum_univ_castSucc]
    change (∑ p : Fin k, (active k u p).val) + min 3 (u-3*k) = _
    rw [ih]
    omega

private theorem mono_active (k : ℕ) : Monotone (active k) := by
  intro u v le p
  change min 3 (u-3*p.val) ≤ min 3 (v-3*p.val)
  omega

/-- A starting phase indexes the entire chain cyclically inside one face. -/
def atPhase {k m : ℕ} (F : Blocks k m (k+m)) (v : Word m) (r : Phase k) : Word (k+m) :=
  F.equiv (active k r.val, v)

theorem phase_atPhase {k m : ℕ} (F : Blocks k m (k+m)) (v : Word m) (r : Phase k) :
    phase k (atPhase F v r) = r + phase k v := by
  have bound := ZMod.val_lt r
  change r.val < 3*k+1 at bound
  simp only [atPhase,phase,F.rank_eq,rank_active,min_eq_left (show r.val ≤ 3*k by omega),
    Nat.cast_add,ZMod.natCast_zmod_val]

/-- Every pair of distinct phases has comparable representatives inside
the same face at distance at most `k`. This includes pairs that cross
the reset in a band of any width up to a full period. -/
theorem atPhase_conflict {k m : ℕ} (F : Blocks k m (k+m)) (v : Word m)
    {p q : Phase k} (ne : p ≠ q) : WordConflict k (atPhase F v p) (atPhase F v q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    exact ne (add_right_cancel (by simpa only [phase_atPhase] using congrArg (phase k) eq :
      p + phase k v = q + phase k v))
  · rcases le_total p.val q.val with h | h
    · left; exact (F.le_iff ..).mpr ⟨mono_active k h,le_rfl⟩
    · right; exact (F.le_iff ..).mpr ⟨mono_active k h,le_rfl⟩
  · simp only [atPhase,F.dist_eq,dist_self,add_zero]
    exact (card_le_univ _).trans_eq (Fintype.card_fin k)

/-- Gluing the chosen increments along a serial schedule and applying a
single coordinate permutation therefore gives a valid full-face test. -/
theorem serial_test {k m : ℕ} (F : Blocks k m (k+m)) (v : Word m) :
    Test k (univ.image (atPhase F v)) := by
  have inj : Function.Injective (atPhase F v) := by
    intro p q eq
    exact add_right_cancel (by simpa only [phase_atPhase] using congrArg (phase k) eq :
      p + phase k v = q + phase k v)
  refine ⟨by rw [card_image_of_injective _ inj,card_univ,ZMod.card], ?_⟩
  rintro x hx y hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  obtain ⟨q,_,rfl⟩ := mem_image.mp hy
  rcases eq_or_ne p q with rfl | ne
  · simp
  · exact (atPhase_conflict F v ne).2

end WeightedChains.DThree.SerialReset
