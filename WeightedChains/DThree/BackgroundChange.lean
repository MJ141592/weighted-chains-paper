import WeightedChains.DThree.PathPolynomial.Fibres
import WeightedChains.DThree.SquareCuts

/-!
# Changing a single background before normalizing the phase masses

A unit of mass at a type is spread uniformly over its labelled orbit.
For each of the three completions of a background use one such unit,
provided that the completion belongs to the chosen side. The rank
adjustment automatically subtracts the compensation used in the
three-coordinate argument.
-/
namespace WeightedChains.DThree.SquareCover
open WeightedChains.Cube Eventual BandTransport Finset
open Diagonal (Perm rotate marks orbitSum)
noncomputable section
variable {k n : ℕ}

theorem singleton_phase (r : Phase k) (y : Word n) :
    ∑ z ∈ family n k r, avg {z} y = if phase k y = r then 1 else 0 := by
  rw [singleton_sum]
  have count : orbitSum (family n k r) y =
      if phase k y = r then Fintype.card (Perm n) else 0 := by
    by_cases h : phase k y = r <;> simp [orbitSum,marks,phase_rotate,h]
  by_cases h : phase k y = r
  · have hp : (Fintype.card (Perm n):ℝ) ≠ 0 := by positivity
    simp [avg,count,h,hp]
  simp [avg,count,h]

def ray (s : Fin 2) (x : Word n) (i : Fin n) (z : Word n) : ℝ :=
  ∑ a, if side (line s x i a) = s then avg {z} (line s x i a) else 0

/-- Counts left after omitting the distinguished position. -/
def background (x : Word n) (i : Fin n) : Digit → ℕ :=
  fun d ↦ typeOf x d - if x i = d then 1 else 0

private theorem line_type (s : Fin 2) (x : Word n) (i : Fin n) (a : Fin 3) (d : Digit) :
    typeOf (line s x i a) d = (if digit s a = d then 1 else 0) + background x i d := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have eq : line s x i a = i.insertNth (α := fun _ ↦ Digit) (digit s a) (i.removeNth x) := by
      funext j
      refine i.succAboveCases ?_ (fun l ↦ ?_) j
      · simp [line]
      · simp [line,Fin.succAbove_ne,Fin.removeNth]
    have e := PathPolynomial.type_insert i (x i) (i.removeNth x) d
    rw [Fin.insertNth_self_removeNth] at e
    rw [eq,PathPolynomial.type_insert,background,e,Nat.add_sub_cancel_left]

private theorem orbit_factor (s : Fin 2) (x : Word n) (i : Fin n) (a : Fin 3) :
    typeOf (line s x i a) (digit s a) * Nat.multinomial univ (typeOf (line s x i a)) =
      n * Nat.multinomial univ (background x i) := by
  let d := digit s a
  let u : Digit → ℕ := fun e ↦ if d = e then 1 else 0
  let t := typeOf (line s x i a)
  have size : ∑ e, u e = 1 := by simp [u]
  have spec : Nat.multinomial univ u = 1 := by
    have h := Nat.multinomial_spec univ u
    rw [size] at h
    have f (e) : (u e).factorial = 1 := by unfold u; split <;> rfl
    simpa [f] using h
  have split (e) : t e = u e + background x i e := line_type s x i a e
  have le : u ≤ t := fun e ↦ (Nat.le_add_right _ _).trans_eq (split e).symm
  have rem : t - u = background x i := by funext e; rw [Pi.sub_apply,split,Nat.add_sub_cancel_left]
  have one (e) : (t e).choose (u e) = if d = e then t e else 1 := by
    unfold u
    split <;> simp
  have h := FibreTypes.choose_multinomial (n := n) (t := t) (sum_typeOf _) size le
  simpa [one,spec,rem,t,d] using h

/-- A unit of orbit mass gives the three count coefficients of the
background formula, with one common scaling factor for all completions. -/
theorem ray_counts (s : Fin 2) (x : Word n) (i : Fin n) (z : Word n) :
    (n:ℝ) * Nat.multinomial univ (background x i) * ray s x i z =
      ∑ a, if side (line s x i a) = s ∧ typeOf z = typeOf (line s x i a)
        then (typeOf z (digit s a) : ℝ) else 0 := by
  classical
  rw [ray,mul_sum]
  apply sum_congr rfl
  intro a _
  let y := line s x i a
  have hp : (Fintype.card (Perm n):ℝ) ≠ 0 := by positivity
  have av : avg {z} y = SquareOrbitCover.density {z} (typeOf y) := by
    rw [avg,←SquareOrbitCover.density_rotate,mul_div_cancel_right₀ _ hp]
  by_cases hs : side y = s
  · by_cases h : typeOf z = typeOf y
    · have e : (typeOf y (digit s a):ℝ) * Nat.multinomial univ (typeOf y) =
          (n:ℝ) * Nat.multinomial univ (background x i) := by
        exact_mod_cast orbit_factor s x i a
      have pos : (Nat.multinomial univ (typeOf y):ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.multinomial_pos ..)).ne'
      simp only [show line s x i a = y from rfl,hs,h,and_self,if_true,av,
        SquareOrbitCover.density,filter_singleton,card_singleton,Nat.cast_one,←e]
      field_simp
    · simp [show line s x i a = y from rfl,hs,h,av,SquareOrbitCover.density]
  · simp [show line s x i a = y from rfl,hs]

theorem ray_mass (s : Fin 2) (x : Word (k^2)) (i : Fin (k^2)) (r : Phase k) :
    mass r (ray s x i) =
      ∑ a, if side (line s x i a) = s ∧ phase k (line s x i a) = r then 1 else 0 := by
  unfold mass ray
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : side (line s x i a) = s <;> simp [h,singleton_phase]

namespace Profile
variable (T : Profile k)

theorem normalized_change (s : Fin 2) (x : Word (k^2)) (i : Fin (k^2)) (z : Word (k^2))
    (hz : T.long (phase k z)) :
    change T.long T.redistribution s x i z =
      ray s x i z - mass (phase k z) (ray s x i) * (T.ψ z / mass (phase k z) T.ψ) := by
  classical
  rw [ray_mass,ray,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  let y := line s x i a
  by_cases hs : side y = s
  · by_cases e : phase k y = phase k z
    · simp only [pointChange,show line s x i a = y from rfl,hs,e,hz,redistribution,
        and_self,if_true,one_mul]
    · have zero : avg {z} y = 0 := by
        apply avg_zero_of_phase (k := k)
        intro t ht
        rw [mem_singleton.mp ht]
        exact Ne.symm e
      simp [pointChange,show line s x i a = y from rfl,hs,e,Ne.symm e,zero,redistribution]
  · simp [pointChange,show line s x i a = y from rfl,hs]

theorem long_adjust_ray (s : Fin 2) (x : Word (k^2)) (i : Fin (k^2)) (t : ℝ)
    (z : Word (k^2)) (hz : T.long (phase k z)) :
    adjust (T.ρ * height k) (fun u ↦ T.longRaw u + t * ray s x i u) T.ψ z =
      T.longMass z + t * change T.long T.redistribution s x i z := by
  rw [T.normalized_change s x i z hz]
  have add (r : Phase k) :
      mass r (fun u ↦ T.longRaw u + t * ray s x i u) =
        mass r T.longRaw + t * mass r (ray s x i) := by
    simp only [mass,sum_add_distrib,mul_sum]
  unfold longMass adjust
  rw [add]
  ring

/-- As an alternative to fixed capacities and a tight-cut check, the
caps and schedules can also be chosen afresh for each perturbed input. -/
theorem exact_of_backgrounds (hk : 100 ≤ k) (S : T.ShortCuts) (L : T.LongCuts)
    (vary : ∀ s x i (ε : ℝ), ε ≠ 0 → ∃ (t : ℝ) (M : Measure (k^2) k),
      0 < ε*t ∧ M.cost ≤ T.ρ * height k ∧ ∀ z, T.long (phase k z) →
        adjust (T.ρ * height k) (fun u ↦ T.longRaw u + t * ray s x i u) T.ψ z ≤ M.load z)
    {B : Finset (Word (k^2))} (sep : KSeparated (B : Set (Word (k^2))) k) :
    B.card ≤ (lowerResidueFinset (k^2) 3 k).card ∧
    (B.card = (lowerResidueFinset (k^2) 3 k).card ↔
      B = lowerResidueFinset (k^2) 3 k ∨ B = upperResidueFinset (k^2) 3 k) := by
  apply T.exact_of_adjustable hk (T.transports_of_cuts (by omega) S L).some _ sep
  intro s x i ε ne
  obtain ⟨t,M,ht,cost,loads⟩ := vary s x i ε ne
  exact ⟨t,M,ht,cost,fun z hz ↦ (T.long_adjust_ray s x i t z hz).symm.trans_le (loads z hz)⟩

end Profile
end
end WeightedChains.DThree.SquareCover
