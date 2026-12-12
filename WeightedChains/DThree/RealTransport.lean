import WeightedChains.DThree.MinorityHall
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite real transports with upper and lower bounds

Minimize the sum of squared marginal errors on the box of edge
capacities. If the errors do not vanish, their signs give a violated
cut. The proof needs neither rational prices nor path decomposition.
-/

namespace WeightedChains.DThree.RealTransport
open Finset
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

def row (f : α → β → ℝ) (x : α) := ∑ y, f x y
def col (f : α → β → ℝ) (y : β) := ∑ x, f x y

private def energy (μ : α → ℝ) (ν : β → ℝ) (f : α → β → ℝ) :=
  (∑ x, (μ x - row f x)^2) + ∑ y, (ν y - col f y)^2

private theorem change_sq [DecidableEq α] (a : α) (u : α → ℝ) (t : ℝ) :
    (∑ i, (u i - (if i = a then t else 0))^2) =
      (∑ i, (u i)^2) + (t^2 - 2 * u a * t) := by
  have h (i : α) : (u i - (if i = a then t else 0))^2 =
      (u i)^2 + if i = a then t^2 - 2 * u a * t else 0 := by
    split
    · subst i; ring
    · ring
  simp only [h, sum_add_distrib, sum_ite_eq',mem_univ,if_true]

private theorem stationary {μ : α → ℝ} {ν : β → ℝ} {f c : α → β → ℝ}
    (box : f ∈ Set.Icc 0 c) (optimal : IsMinOn (energy μ ν) (Set.Icc 0 c) f)
    (a : α) (b : β) (t : ℝ) (lo : 0 ≤ f a b + t) (hi : f a b + t ≤ c a b) :
    0 ≤ t * (t - ((μ a - row f a) + (ν b - col f b))) := by
  classical
  let g (x : α) (y : β) := f x y + if x = a then (if y = b then t else 0) else 0
  have valid (x : α) (y : β) : 0 ≤ g x y ∧ g x y ≤ c x y := by
    by_cases ex : x = a
    · subst x
      by_cases ey : y = b
      · subst y; simpa [g] using And.intro lo hi
      · simpa [g,ey] using And.intro (show 0 ≤ f a y from box.1 a y) (box.2 a y)
    · simpa [g,ex] using And.intro (show 0 ≤ f x y from box.1 x y) (box.2 x y)
  have step : energy μ ν f ≤ energy μ ν g := optimal (show g ∈ Set.Icc 0 c from
    ⟨fun x y ↦ (valid x y).1,fun x y ↦ (valid x y).2⟩)
  have r (x : α) : μ x - row g x = μ x - row f x - if x = a then t else 0 := by
    by_cases h : x = a <;> simp [row,g,h,sum_add_distrib,sub_add_eq_sub_sub]
  have s (y : β) : ν y - col g y = ν y - col f y - if y = b then t else 0 := by
    simp [col,g,sum_add_distrib,sub_add_eq_sub_sub]
  unfold energy at step
  simp only [r,s] at step
  rw [change_sq a (fun x ↦ μ x - row f x),change_sq b (fun y ↦ ν y - col f y)] at step
  linarith only [step]

private theorem full_or_zero {z f c : ℝ} (lo : 0 ≤ f) (hi : f ≤ c)
    (localmin : ∀ t, 0 ≤ f+t → f+t ≤ c → 0 ≤ t*(t-z)) :
    (0 < z → f = c) ∧ (z < 0 → f = 0) := by
  constructor
  · intro hz
    by_contra ne
    let t := min (c-f) (z/2)
    have ht : 0 < t := lt_min (sub_pos.mpr (lt_of_le_of_ne hi ne)) (by linarith)
    have small : t < z := (min_le_right ..).trans_lt (by linarith)
    have fits : f+t ≤ c := by linarith [show t ≤ c-f from min_le_left ..]
    exact (mul_neg_of_pos_of_neg ht (sub_neg.mpr small)).not_ge (localmin t (by linarith) fits)
  · intro hz
    by_contra ne
    let t := max (-f) (z/2)
    have ht : t < 0 := max_lt (neg_neg_of_pos (lt_of_le_of_ne lo (Ne.symm ne))) (by linarith)
    have small : z < t := lt_of_lt_of_le (by linarith : z < z/2) (le_max_right ..)
    have fits : 0 ≤ f+t := by linarith [show -f ≤ t from le_max_left ..]
    exact (mul_neg_of_neg_of_pos ht (sub_pos.mpr small)).not_ge (localmin t fits (by linarith))

variable [DecidableEq β]

/-- The capacitated bipartite cut inequality, with a complete matrix.
Missing edges are encoded by zero. -/
def Cuts (μ : α → ℝ) (ν : β → ℝ) (c : α → β → ℝ) : Prop :=
  ∀ (U : Finset α) (V : Finset β), ∑ x ∈ U, μ x ≤
    (∑ y ∈ V, ν y) + ∑ x ∈ U, ∑ y ∈ Vᶜ, c x y

theorem transport {μ : α → ℝ} {ν : β → ℝ} {c : α → β → ℝ}
    (positive : 0 ≤ c) (balance : ∑ x, μ x = ∑ y, ν y) (cuts : Cuts μ ν c) :
    ∃ f ∈ Set.Icc 0 c, row f = μ ∧ col f = ν := by
  classical
  have cont : Continuous (energy μ ν) := by
    unfold energy row col
    fun_prop
  obtain ⟨f,hf,opt⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc 0 c).Nonempty from ⟨0,le_rfl,positive⟩) cont.continuousOn
  have test (x y) := full_or_zero (show 0 ≤ f x y from hf.1 x y) (hf.2 x y)
    (stationary hf opt x y)
  let U := univ.filter fun x ↦ row f x < μ x
  let V := univ.filter fun y ↦ ν y < col f y
  have u (x : α) : x ∈ U ↔ row f x < μ x := by simp [U]
  have v (y : β) : y ∈ V ↔ ν y < col f y := by simp [V]
  have fixed (x) (h : x ∈ U) (y) (g : y ∈ Vᶜ) : f x y = c x y := by
    apply (test x y).1
    rw [mem_compl,v] at g
    linarith [(u x).mp h]
  have absent (y) (h : y ∈ V) (x) (g : x ∈ Uᶜ) : f x y = 0 := by
    apply (test x y).2
    rw [mem_compl,u] at g
    linarith [(v y).mp h]
  have eq : ∑ x ∈ U, row f x = (∑ y ∈ V, col f y) + ∑ x ∈ U, ∑ y ∈ Vᶜ, c x y := by
    have incoming (y) (h : y ∈ V) : col f y = ∑ x ∈ U, f x y := by
      rw [col,←sum_add_sum_compl U,sum_eq_zero (absent y h),add_zero]
    rw [sum_congr rfl incoming,sum_comm (s := V),←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [←sum_congr rfl (fixed x hx),sum_add_sum_compl]
    rfl
  have cu := cuts U V
  have ru := sum_le_sum (s := U) (fun x hx ↦ ((u x).mp hx).le)
  have cv := sum_le_sum (s := V) (fun y hy ↦ ((v y).mp hy).le)
  have r (x : α) : μ x ≤ row f x := by
    by_contra! h
    have := sum_lt_sum (s := U) (fun i hi ↦ ((u i).mp hi).le) ⟨x,(u x).mpr h,h⟩
    linarith
  have s (y : β) : col f y ≤ ν y := by
    by_contra! h
    have := sum_lt_sum (s := V) (fun i hi ↦ ((v i).mp hi).le) ⟨y,(v y).mpr h,h⟩
    linarith
  have same : ∑ x, row f x = ∑ y, col f y := sum_comm
  have rr := sum_le_sum (s := univ) (fun i _ ↦ r i)
  have ss := sum_le_sum (s := univ) (fun i _ ↦ s i)
  refine ⟨f,hf,funext fun x ↦ le_antisymm ?_ (r x),funext fun y ↦ le_antisymm (s y) ?_⟩
  · by_contra! h
    have := sum_lt_sum (s := univ) (fun i _ ↦ r i) ⟨x,mem_univ _,h⟩
    linarith
  · by_contra! h
    have := sum_lt_sum (s := univ) (fun i _ ↦ s i) ⟨y,mem_univ _,h⟩
    linarith

variable [DecidableEq α]

/-- The capacity left on a cut, plus what the reverse test sends
the other way. This is the amount available to pay for shortages. -/
def spare (c g : α → β → ℝ) (U : Finset α) (V : Finset β) :=
  (∑ x ∈ U, ∑ y ∈ Vᶜ, (c x y - g x y)) + ∑ y ∈ V, ∑ x ∈ Uᶜ, g x y

theorem test_cut {μ : α → ℝ} {ν : β → ℝ} {c g : α → β → ℝ}
    (sends : ∀ y, col g y ≤ ν y)
    {U : Finset α} {V : Finset β}
    (enough : ∑ x ∈ U, (μ x - row g x) ≤ spare c g U V) :
    ∑ x ∈ U, μ x ≤ (∑ y ∈ V, ν y) + ∑ x ∈ U, ∑ y ∈ Vᶜ, c x y := by
  have h := sum_le_sum (s := V) fun y _ ↦ sends y
  have rows : ∑ x ∈ U, row g x = (∑ x ∈ U, ∑ y ∈ V, g x y) + ∑ x ∈ U, ∑ y ∈ Vᶜ, g x y := by
    simp only [←sum_add_distrib,sum_add_sum_compl,row]
  have cols : ∑ y ∈ V, col g y = (∑ x ∈ U, ∑ y ∈ V, g x y) + ∑ y ∈ V, ∑ x ∈ Uᶜ, g x y := by
    rw [sum_comm (s := U)]
    simp only [←sum_add_distrib,sum_add_sum_compl,col]
  rw [cols] at h
  simp only [spare,sum_sub_distrib,rows] at enough
  linarith only [h,enough]

open MinorityHall
variable {ι : Type*} [Fintype ι]

/-- An ordinary edge from each box site to the corresponding site
on the other side has full capacity. It suffices to check minority
cuts for each of the two tests. Matrices use left-right order even
when the test is performed in reverse. -/
theorem transport_of_tests {μ : α → ℝ} {ν : β → ℝ} {c f g : α → β → ℝ}
    (positive : 0 ≤ c) (left : 0 ≤ μ) (right : 0 ≤ ν)
    (balance : ∑ x, μ x = ∑ y, ν y)
    (l : ι ↪ α) (r : ι ↪ β) (same : ∀ i, ∑ x, μ x ≤ c (l i) (r i))
    (forward : ∀ x, row f x ≤ μ x) (reverse : ∀ y, col g y ≤ ν y)
    (small : ∀ U V, IsMinority l U → ∑ x ∈ U, (μ x - row g x) ≤ spare c g U V)
    (dual : ∀ V U, IsMinority r V → ∑ y ∈ V, (ν y - col f y) ≤
      spare (Function.swap c) (Function.swap f) V U) :
    ∃ h ∈ Set.Icc 0 c, row h = μ ∧ col h = ν := by
  classical
  apply transport positive balance
  intro U V
  by_cases few : IsMinority l U
  · exact test_cut reverse (small U V few)
  by_cases crossed : ∃ i, l i ∈ U ∧ r i ∈ Vᶜ
  · obtain ⟨i,hi,hj⟩ := crossed
    have cp (x y) : 0 ≤ c x y := positive x y
    apply le_add_of_nonneg_of_le (sum_nonneg fun y _ ↦ right y)
    have sub : ∑ x ∈ U, μ x ≤ ∑ x, μ x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ ↦ left x)
    refine sub.trans ((same i).trans ?_)
    have h := single_le_sum (s := Vᶜ) (fun y _ ↦ cp (l i) y) hj
    exact h.trans (single_le_sum (s := U) (f := fun x ↦ ∑ y ∈ Vᶜ, c x y)
      (fun x _ ↦ sum_nonneg fun y _ ↦ cp x y) hi)
  have minority : IsMinority r Vᶜ := by
    have incl : Vᶜ.preimage r r.injective.injOn ⊆ (U.preimage l l.injective.injOn)ᶜ := by
      intro i hi
      exact mem_compl.mpr fun h ↦ crossed ⟨i,mem_preimage.mp h,mem_preimage.mp hi⟩
    have card := card_le_card incl
    have sum := (U.preimage l l.injective.injOn).card_compl_add_card
    unfold IsMinority at few ⊢
    omega
  have pay := test_cut (g := Function.swap f) (μ := ν) (ν := μ)
    (fun x ↦ forward x) (dual Vᶜ Uᶜ minority)
  rw [compl_compl,sum_comm (s := Vᶜ)] at pay
  simp only [Function.swap] at pay
  linarith only [pay,U.sum_add_sum_compl μ,V.sum_add_sum_compl ν,balance]

omit [DecidableEq α] in
/-- Subtracting a common floor preserves balance. Apply the preceding
cut test to the residual capacities, then add the prescribed flow back. -/
theorem transport_with_floors {μ : α → ℝ} {ν : β → ℝ} {c d : α → β → ℝ}
    (ordered : d ≤ c) (balance : ∑ x, μ x = ∑ y, ν y)
    (cuts : Cuts (μ - row d) (ν - col d) (c-d)) :
    ∃ f ∈ Set.Icc d c, row f = μ ∧ col f = ν := by
  have balanced : ∑ x, (μ-row d) x = ∑ y, (ν-col d) y := by
    simp only [Pi.sub_apply,sum_sub_distrib,balance,row,col]
    rw [sum_comm (s := (univ : Finset α))]
  obtain ⟨h,box,rows,cols⟩ := transport (c := c - d)
    (fun x y ↦ sub_nonneg.mpr (ordered x y)) balanced cuts
  refine ⟨h+d,⟨fun x y ↦ le_add_of_nonneg_left (box.1 x y),
    fun x y ↦ le_sub_iff_add_le.mp (box.2 x y)⟩,?_,?_⟩
  · rw [show row (h+d) = row h + row d by ext x; simp [row,sum_add_distrib],rows,sub_add_cancel]
  · rw [show col (h+d) = col h + col d by ext y; simp [col,sum_add_distrib],cols,sub_add_cancel]

end
end WeightedChains.DThree.RealTransport
