import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Unbiased monotone rounding of the three upper digit tails

On an unwrapped Gaussian list the first and last upper tails have constant
difference. Round their sum, then split that integer using a second uniform
threshold. The middle tail is the remainder of the rank. The same two
thresholds work simultaneously at every site.
-/

namespace WeightedChains.DThree.TailRounding
open MeasureTheory Set
noncomputable section

def pick (x u : ℝ) : ℤ := if u ≤ Int.fract x then ⌊x⌋ + 1 else ⌊x⌋

theorem pick_mono (u : ℝ) : Monotone (fun x ↦ pick x u) := by
  intro x y h
  rcases (Int.floor_mono h).eq_or_lt with same | less
  · have le : Int.fract x ≤ Int.fract y := by
      rw [Int.fract,Int.fract,same]
      linarith
    simp only [pick,same]
    split_ifs <;> first | omega | linarith
  · simp only [pick]; split_ifs <;> omega

theorem pick_add (x u : ℝ) (i : ℤ) : pick (x+i) u = pick x u + i := by
  simp only [pick,Int.fract_add_intCast,Int.floor_add_intCast]
  split <;> omega

theorem pick_error (x u : ℝ) : |(pick x u : ℝ) - x| ≤ 1 := by
  rw [abs_le]
  unfold pick
  split <;> push_cast <;> constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

def mix (x : ℝ) (f : ℤ → ℝ) : ℝ :=
  Int.fract x * f (⌊x⌋+1) + (1-Int.fract x) * f ⌊x⌋

theorem integrate_pick (x : ℝ) (f : ℤ → ℝ) :
    (∫ u in Ioc (0:ℝ) 1, f (pick x u)) = mix x f := by
  let p := Int.fract x
  have hp : 0 ≤ p := Int.fract_nonneg _
  have lp : p ≤ 1 := (Int.fract_lt_one _).le
  have l : EqOn (fun u ↦ f (pick x u)) (fun _ ↦ f (⌊x⌋+1)) (Ioc 0 p) :=
    fun _ h ↦ congrArg f (if_pos h.2)
  have r : EqOn (fun u ↦ f (pick x u)) (fun _ ↦ f ⌊x⌋) (Ioc p 1) :=
    fun _ h ↦ congrArg f (if_neg h.1.not_ge)
  have il : IntegrableOn (fun u ↦ f (pick x u)) (Ioc 0 p) volume :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun l.symm measurableSet_Ioc
  have ir : IntegrableOn (fun u ↦ f (pick x u)) (Ioc p 1) volume :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun r.symm measurableSet_Ioc
  rw [← Ioc_union_Ioc_eq_Ioc hp lp, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc il ir, setIntegral_congr_fun measurableSet_Ioc l,
    setIntegral_congr_fun measurableSet_Ioc r]
  simp only [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hp,
    max_eq_left (sub_nonneg.mpr lp), smul_eq_mul, mix,p]

/-- A site at an integer rank. Inputs in the interior have gaps of order n,
so the bounded rounding error keeps all digit counts nonnegative. -/
structure Site where
  a : ℝ
  b : ℝ
  c : ℝ
  rank : ℤ
  sum : a + b + c = rank

namespace Site
variable (x y : Site)
def outer := x.a+x.c
def gap := x.a-x.c
def pair (u : ℝ) := pick x.outer u
def first (u v : ℝ) := pick (((x.pair u:ℝ)+x.gap)/2) v
def middle (u : ℝ) := x.rank - x.pair u
def last (u v : ℝ) := x.pair u - x.first u v

theorem ranks (u v : ℝ) : x.first u v + x.middle u + x.last u v = x.rank := by
  unfold middle last
  omega

theorem errors (u v : ℝ) :
    |(x.first u v:ℝ) - x.a| ≤ 3/2 ∧ |(x.middle u:ℝ) - x.b| ≤ 1 ∧
    |(x.last u v:ℝ) - x.c| ≤ 3/2 := by
  have sum := x.sum
  have e : |(x.pair u : ℝ) - (x.a + x.c)| ≤ 1 := pick_error _ _
  have f : |(x.first u v:ℝ) - ((x.pair u:ℝ) + (x.a-x.c))/2| ≤ 1 := pick_error _ _
  unfold middle last
  push_cast
  rw [abs_le] at e f
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem ordered (same : x.gap = y.gap) (outer_le : x.outer ≤ y.outer) (mid_le : x.b ≤ y.b)
    (u v : ℝ) : x.first u v ≤ y.first u v ∧ x.middle u ≤ y.middle u ∧ x.last u v ≤ y.last u v := by
  have mos : x.pair u ≤ y.pair u := pick_mono u outer_le
  have mor : (x.pair u:ℝ) ≤ (y.pair u:ℝ) := by exact_mod_cast mos
  refine ⟨pick_mono v (by rw [same]; linarith),?_,?_⟩
  · have bound : y.outer ≤ x.outer + ((y.rank - x.rank:ℤ):ℝ) := by
      unfold outer; push_cast; linarith [x.sum,y.sum]
    have inc := pick_mono u bound
    dsimp only at inc
    rw [pick_add] at inc
    unfold middle pair
    omega
  · have bound : ((y.pair u:ℝ)+y.gap)/2 ≤
        ((x.pair u:ℝ)+x.gap)/2 + ((y.pair u - x.pair u:ℤ):ℝ) := by
      push_cast; linarith
    have inc := pick_mono v bound
    dsimp only at inc
    rw [pick_add] at inc
    unfold last first
    omega

/-- The expected value of every affine observable is unchanged. -/
theorem unbiased (a b c d : ℝ) :
    (∫ u in Ioc (0:ℝ) 1, ∫ v in Ioc (0:ℝ) 1,
      a * x.first u v + b * x.middle u + c * x.last u v + d) =
      a*x.a + b*x.b + c*x.c + d := by
  let f (s i : ℤ) := a * (i:ℝ) + b * (x.rank - (s:ℝ)) + c * ((s:ℝ)-i) + d
  let g (s : ℤ) := a * (((s:ℝ)+x.gap)/2) + b * (x.rank - (s:ℝ)) +
    c * (((s:ℝ)-x.gap)/2) + d
  have inner (s : ℤ) : (∫ v in Ioc (0:ℝ) 1, f s (pick (((s:ℝ)+x.gap)/2) v)) = g s := by
    rw [integrate_pick,mix]
    simp only [f,g,Int.fract,Int.cast_add,Int.cast_one]
    ring
  simp only [first,middle,last,Int.cast_sub]
  change (∫ u in Ioc (0:ℝ) 1, ∫ v in Ioc (0:ℝ) 1,
    f (x.pair u) (pick (((x.pair u:ℝ)+x.gap)/2) v)) = _
  simp only [inner,pair]
  rw [integrate_pick,mix]
  simp only [g,Int.fract,gap,outer,Int.cast_add,Int.cast_one,←x.sum]
  ring


theorem compare {x ε : ℝ} (f g : ℤ → ℝ)
    (bound : ∀ u, |f (pick x u) - g (pick x u)| ≤ ε) :
    |(∫ u in Ioc (0:ℝ) 1, f (pick x u)) - (∫ u in Ioc (0:ℝ) 1, g (pick x u))| ≤ ε := by
  have left := bound 0
  have right := bound 1
  have hz := Int.fract_nonneg x
  have ho := Int.fract_lt_one x
  simp only [pick,if_pos hz,if_neg ho.not_ge,abs_le] at left right
  rw [integrate_pick,integrate_pick,mix,mix,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left left.1 hz,
      mul_le_mul_of_nonneg_left right.1 (sub_nonneg.mpr ho.le)]
  · linarith only [mul_le_mul_of_nonneg_left left.2 hz,
      mul_le_mul_of_nonneg_left right.2 (sub_nonneg.mpr ho.le)]

/-- For a smooth translation kernel use its affine Taylor polynomial.
Any uniform bound on the remainder over this fixed box is also a bound
on the bias of the smoothed density. -/
theorem bias (f : ℤ → ℤ → ℤ → ℝ) (a b c d ε : ℝ)
    (err : ∀ i j l : ℤ, i+j+l = x.rank → |(i:ℝ) - x.a| ≤ 3/2 →
      |(j:ℝ) - x.b| ≤ 1 → |(l:ℝ) - x.c| ≤ 3/2 →
      |f i j l - (a * i + b * j + c * l + d)| ≤ ε) :
    |(∫ u in Ioc (0:ℝ) 1, ∫ v in Ioc (0:ℝ) 1, f (x.first u v) (x.middle u) (x.last u v))
      - (a*x.a + b*x.b + c*x.c + d)| ≤ ε := by
  rw [← x.unbiased]
  let F (s i : ℤ) := f i (x.rank-s) (s-i)
  let G (s i : ℤ) := a * (i:ℝ) + b * ((x.rank-s:ℤ):ℝ) + c * ((s-i:ℤ):ℝ) + d
  let eval (g : ℤ → ℤ → ℝ) (s : ℤ) := ∫ v in Ioc (0:ℝ) 1, g s (pick (((s:ℝ)+x.gap)/2) v)
  apply compare (x := x.outer) (eval F) (eval G)
  intro u
  apply compare (x := ((x.pair u:ℝ)+x.gap)/2) (F (x.pair u)) (G (x.pair u))
  intro v
  obtain ⟨ei,ej,el⟩ := x.errors u v
  exact err _ _ _ (x.ranks u v) ei ej el

end Site
end
end WeightedChains.DThree.TailRounding
