import WeightedChains.DThree.SquareCover
import WeightedChains.DThree.ErasedBlock

/-!
# Real gluing for the ordinary part of a band

Join an existing weighted prefix to the next edge by conditioning on
the common digit type. At a type of mass zero all its incident prices
vanish. A permutation of the new edge aligns the two labelled words.
-/
namespace WeightedChains.DThree.BandTransport
open WeightedChains.Cube Eventual Finset
open Diagonal (rotate Perm)
noncomputable section

variable {n k D : ℕ} {ι τ : Type} [Fintype ι] [Fintype τ]

/-- Couple finite distributions over the fibres of a common map. -/
theorem join_masses {α : Type} (u : ι → α) (v : τ → α) (p : ι → ℝ) (q : τ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (same : ∀ f : α → ℝ, ∑ i, p i * f (u i) = ∑ j, q j * f (v j)) :
    ∃ c : ι → τ → ℝ, (∀ i j, 0 ≤ c i j) ∧
      (∀ i j, 0 < c i j → u i = v j) ∧ (∀ i, ∑ j, c i j = p i) ∧ (∀ j, ∑ i, c i j = q j) := by
  classical
  let m (a : α) := ∑ i, if u i = a then p i else 0
  have mq (a) : m a = ∑ j, if v j = a then q j else 0 := by
    simpa [m] using same (fun x ↦ if x = a then 1 else 0)
  have pi (i) : p i ≤ m (u i) := by
    unfold m
    rw [←sum_filter]
    exact single_le_sum (fun j _ ↦ hp j) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have qj (j) : q j ≤ m (v j) := by
    rw [mq,←sum_filter]
    exact single_le_sum (fun i _ ↦ hq i) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  let c (i : ι) (j : τ) := if u i = v j then p i * q j / m (u i) else 0
  refine ⟨c,fun i j ↦ ?_,fun i j h ↦ ?_,fun i ↦ ?_,fun j ↦ ?_⟩
  · unfold c
    split
    · exact div_nonneg (mul_nonneg (hp _) (hq _)) ((hp i).trans (pi i))
    · exact le_rfl
  · by_contra ne
    simp [c,ne] at h
  · by_cases h : p i = 0
    · simp [c,h]
    have pos := (lt_of_le_of_ne (hp i) (Ne.symm h)).trans_le (pi i)
    calc
      _ = p i * (∑ j, if v j = u i then q j else 0) / m (u i) := by
        rw [mul_sum,sum_div]
        exact sum_congr rfl fun j _ ↦ by simp [c,eq_comm,mul_ite,ite_div]
      _ = p i := by rw [←mq,mul_div_cancel_right₀ _ pos.ne']
  · by_cases h : q j = 0
    · simp [c,h]
    have pos := (lt_of_le_of_ne (hq j) (Ne.symm h)).trans_le (qj j)
    calc
      _ = (∑ i, if u i = v j then p i else 0) * q j / m (v j) := by
        rw [sum_mul,sum_div]
        apply sum_congr rfl
        intro i _
        by_cases e : u i = v j <;> simp [c,e]
      _ = q j := mul_div_cancel_left₀ _ pos.ne'

namespace Tables
variable (T : Tables n k D ι τ)

/-- The row set is allowed to grow at each step. -/
structure Prefix (d : ℕ) where
  I : Type
  fin : Fintype I
  price : I → ℝ
  path : I → ℕ → Word n
  paid : ∀ i, 0 ≤ price i
  ordinary : ∀ i, 0 < price i → ∀ j < d,
    path i j ≤ path i (j+1) ∧ rank (path i (j+1)) = rank (path i j) + 1
  marginal : ∀ j ≤ d, ∀ f, Invariant f →
    ∑ i, price i * f (path i j) = T.residual j f

attribute [local instance] Prefix.fin

private theorem start (pos : 0 < D) : Nonempty (T.Prefix 0) := by
  refine ⟨⟨ι,inferInstance,T.flow 0,fun i _ ↦ T.src 0 i,T.nonneg 0 pos,
    fun _ _ j h ↦ (Nat.not_lt_zero j h).elim,?_⟩⟩
  intro j hj f hf
  rw [show j = 0 by omega,residual,T.left 0 pos f hf,add_sub_cancel_left]

private theorem extend {d : ℕ} (P : T.Prefix d) (lt : d < D) : Nonempty (T.Prefix (d+1)) := by
  let u (i : P.I) := typeOf (P.path i d)
  let v (e : ι) := typeOf (T.src d e)
  have same (f : (Digit → ℕ) → ℝ) : ∑ i, P.price i * f (u i) = ∑ e, T.flow d e * f (v e) := by
    have inv : Invariant (fun x : Word n ↦ f (typeOf x)) := fun _ _ h ↦ congrArg f h
    change ∑ i, P.price i * (fun x : Word n ↦ f (typeOf x)) (P.path i d) = _
    rw [P.marginal d le_rfl _ inv,residual,T.left d lt _ inv,add_sub_cancel_left]
  obtain ⟨c,cp,support,rows,cols⟩ := join_masses u v P.price (T.flow d) P.paid (T.nonneg d lt) same
  have align (i : P.I) (e : ι) : ∃ π : Perm n, 0 < c i e → rotate π (T.src d e) = P.path i d := by
    by_cases h : 0 < c i e
    · obtain ⟨π,eπ⟩ := RelativeOrbit.rotate_of_type (support i e h)
      exact ⟨π,fun _ ↦ eπ⟩
    exact ⟨1,fun a ↦ (h a).elim⟩
  choose π match_src using align
  let path (z : P.I × ι) (j : ℕ) := if j ≤ d then P.path z.1 j
    else rotate (π z.1 z.2) (T.dst d z.2)
  refine ⟨⟨P.I × ι,inferInstance,fun z ↦ c z.1 z.2,path,fun z ↦ cp _ _,?_,?_⟩⟩
  · rintro ⟨i,e⟩ h j hj
    change 0 < c i e at h
    by_cases before : j < d
    · have hp : 0 < P.price i := by
        rw [←rows]
        exact h.trans_le (single_le_sum (fun a _ ↦ cp i a) (mem_univ _))
      simpa only [path,if_pos (show j+1 ≤ d by omega),if_pos before.le] using P.ordinary i hp j before
    · have hr (x : Word n) : rank (rotate (π i e) x) = rank x :=
        Equiv.sum_comp _ (fun a ↦ (x a).val)
      obtain ⟨le,inc⟩ := T.unit d lt e
      simp only [show j = d by omega,path,le_refl,if_true,Nat.not_succ_le_self,if_false,
        ← match_src i e h,hr,inc,and_true]
      exact fun a ↦ le (π i e a)
  · intro j hj f inv
    rw [Fintype.sum_prod_type]
    by_cases prev : j ≤ d
    · simp only [path,if_pos prev,←sum_mul,rows]
      exact P.marginal j prev _ inv
    rw [show j = d+1 by omega,sum_comm,residual,T.right d lt _ inv,add_sub_cancel_left]
    apply sum_congr rfl
    intro e _
    have hf (i : P.I) : f (path (i,e) (d+1)) = f (T.dst d e) := by
      simp only [path,Nat.not_succ_le_self,if_false]
      exact inv _ _ (SquareOrbitCover.typeOf_rotate _ _)
    simp only [hf,←sum_mul,cols]

theorem joined (pos : 0 < D) : Nonempty (T.Prefix D) := by
  suffices ∀ d ≤ D, Nonempty (T.Prefix d) from this _ le_rfl
  intro d
  induction d with
  | zero => exact fun _ ↦ T.start pos
  | succ d ih =>
    intro h
    exact T.extend (ih (by omega)).some h

end Tables
end
end WeightedChains.DThree.BandTransport
