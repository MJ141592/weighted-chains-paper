import WeightedChains.DThree.PathPolynomial.Fibres
import WeightedChains.DThree.PathPolynomial.Fractional

/-!
# A path on every ordered choice of coordinates

Choosing the coordinates of an active word, one at a time without
replacement, gives its falling-factorial coefficient. Summing the
coefficients against a function is dual to summing that function over
all ordered embeddings. The proof works for arbitrary exterior weights.
-/
namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube Eventual Finset
noncomputable section

def drop (t : Counts) (a : Digit) : Counts := fun d ↦ t d - if a=d then 1 else 0

def fee (w : Counts → ℝ) : {l : ℕ} → Word l → Counts → ℝ
  | 0, _, t => w t
  | l+1, u, t => (t (u 0) : ℝ) * fee w (fun i : Fin l ↦ u i.succ) (drop t (u 0))

private theorem remove_head {n : ℕ} (a : Digit) (f : Counts → ℝ) (g : Word (n+1) → ℝ) :
    ∑ x, (typeOf x a : ℝ) * f (drop (typeOf x) a) * g x =
    ∑ i : Fin (n+1), ∑ z : Word n, f (typeOf z) * g (i.insertNth a z) := by
  have digit (x : Word (n+1)) :
      (typeOf x a : ℝ) * f (drop (typeOf x) a) * g x =
      ∑ i, if x i = a then f (drop (typeOf x) a) * g x else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
    rfl
  simp_rw [digit]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let E := Fin.insertNthEquiv (fun _ : Fin (n+1) ↦ Digit) i
  have h (z : Word n) : drop (typeOf (E (a,z))) a = typeOf z := by
    funext d
    change typeOf (i.insertNth (α := fun _ ↦ Digit) a z) d - (if a=d then 1 else 0) = _
    rw [type_insert,Nat.add_sub_cancel_left]
  rw [← E.sum_comp, Fintype.sum_prod_type,sum_comm]
  have at_i (b : Digit) (z : Word n) : E (b,z) i = b := by
    change i.insertNth (α := fun _ ↦ Digit) b z i = b
    simp
  simp only [at_i, sum_ite_eq',mem_univ,if_true,h]
  rfl

/-- Iteration allows the function to depend on the active word index,
so each induction step can freeze a different leading letter. -/
private theorem ordered_nonpos {ι : Type*} {l n : ℕ} (S : Finset ι) (u : ι → Word l)
    (w : Counts → ℝ) (paid : ∀ t, 0 ≤ w t) (g : ι → Word n → ℝ) (fit : l ≤ n)
    (local_sum : ∀ e : Word l → Word n,
      (∀ x y, x ≤ y → e x ≤ e y) → (∀ x y, hammingDistance (e x) (e y) = hammingDistance x y) →
      ∑ j ∈ S, g j (e (u j)) ≤ 0) :
    ∑ j ∈ S, ∑ x, fee w (u j) (typeOf x) * g j x ≤ 0 := by
  induction l generalizing n with
  | zero =>
    rw [sum_comm]
    apply sum_nonpos
    intro x _
    simp only [fee, ←mul_sum]
    refine mul_nonpos_of_nonneg_of_nonpos (paid _) (local_sum (fun _ ↦ x) (fun _ _ _ ↦ le_rfl) ?_)
    intro v z
    rw [Subsingleton.elim v z,dist_self,dist_self]
  | succ l ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [fee,remove_head]
    rw [sum_comm]
    apply sum_nonpos
    intro i _
    apply ih (fun j h ↦ u j h.succ) (fun j z ↦ g j (i.insertNth (u j 0) z)) (by omega)
    intro e mono dist
    let F (x : Word (l+1)) := i.insertNth (α := fun _ ↦ Digit) (x 0) (e (fun j ↦ x j.succ))
    apply local_sum F
    · intro x y le
      exact (le_insert ..).mpr ⟨le 0,mono _ _ (fun j ↦ le j.succ)⟩
    · intro x y
      unfold F
      rw [dist_insert,dist]
      simp only [hammingDistance,differingCoordinates,card_filter,Fin.sum_univ_succ]

def pathFee {k : ℕ} (S : Finset (Word k)) (w : Counts → ℝ) (t : Counts) :=
  ∑ u ∈ S, fee w u t

theorem dual_pathFee {k n : ℕ} (fit : k ≤ n) {S : Finset (Word k)} (test : Test k S)
    (w : Counts → ℝ) (paid : ∀ t, 0 ≤ w t) (g : Word n → ℝ) (adm : Admissible k g) :
    ∑ x, pathFee S w (typeOf x) * g x ≤ 0 := by
  classical
  simp only [pathFee,sum_mul]
  rw [sum_comm]
  apply ordered_nonpos S id w paid (fun _ ↦ g) fit
  intro e mono dist
  have inj : Function.Injective e := by
    intro x y eq
    have zero := dist x y
    rw [eq,dist_self] at zero
    by_contra ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have pos : 0 < hammingDistance x y := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    omega
  have ht : Test k (S.image e) := by
    refine ⟨(card_image_of_injective _ inj).trans test.1, ?_⟩
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨comp,le⟩ := test.2 x hx y hy
    rw [dist]
    exact ⟨comp.imp (mono _ _) (mono _ _),le⟩
  simpa only [sum_image inj.injOn,id] using adm _ ht

end
end WeightedChains.DThree.PathPolynomial
