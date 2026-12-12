import WeightedChains.DThree.PathPolynomial.Ordered

/-!
# Controlling a path polynomial by one large monomial

After division by the largest count, the product is the probability
of success on every trial. The sum of products with one factor omitted
is the number of trials times this probability plus the probability of
exactly one failure. This gives the estimate below without integration.
-/
namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube Eventual Finset
noncomputable section

theorem product_loss {ι : Type*} (S : Finset ι) (f g : ι → ℝ) (M c : ℝ)
    (mp : 0 ≤ M) (cp : 0 ≤ c)
    (bounds : ∀ i, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ M ∧ f i - g i ≤ c) :
    M * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) ≤
      c * (S.card * (∏ i ∈ S, f i) + (M^S.card - ∏ i ∈ S, f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let P := ∏ j ∈ S, f j
    let Q := ∏ j ∈ S, g j
    have q : 0 ≤ Q := prod_nonneg fun j _ ↦ (bounds j).1
    have qp : Q ≤ P := prod_le_prod (fun j _ ↦ (bounds j).1) fun j _ ↦ (bounds j).2.1
    have pm : P ≤ M^S.card := by
      simpa only [prod_const] using
        prod_le_prod (s := S) (fun j _ ↦ (bounds j).1.trans (bounds j).2.1)
          (fun j _ ↦ (bounds j).2.2.1)
    obtain ⟨b,ba,am,ab⟩ := bounds i
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,pow_succ]
    have loss := mul_le_mul_of_nonneg_left (mul_le_mul ab qp q cp) mp
    have gap := mul_nonneg (mul_nonneg cp (sub_nonneg.mpr am)) (sub_nonneg.mpr pm)
    dsimp only [P,Q] at loss gap
    linarith only [loss,gap,mul_le_mul_of_nonneg_left ih (b.trans ba)]

def monoWord {k : ℕ} (t : Counts) (u : Word k) : ℝ := ∏ i, (t (u i):ℝ)
def poly {k : ℕ} (S : Finset (Word k)) (t : Counts) := ∑ u ∈ S, monoWord t u
def clip (t : Counts) (k : ℕ) : Counts := fun d ↦ t d - k

theorem monoWord_nonneg {k : ℕ} (t : Counts) (u : Word k) : 0 ≤ monoWord t u :=
  prod_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem poly_mono {k : ℕ} (S : Finset (Word k)) {t v : Counts} (h : ∀ d, t d ≤ v d) :
    poly S t ≤ poly S v :=
  sum_le_sum fun _ _ ↦ prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) fun _ _ ↦ Nat.cast_le.mpr (h _)

/-- The bound works for any path through all four constant words. -/
theorem poly_clip {k n : ℕ} (hk : 2 ≤ k) (hn : 64*k^2 ≤ n)
    {S : Finset (Word k)} (test : Test k S) (all : ∀ d : Digit, (fun _ ↦ d) ∈ S)
    (x : Word n) :
    0 < poly S (typeOf x) ∧ 3/4 * poly S (typeOf x) ≤ poly S (clip (typeOf x) k) := by
  let t := typeOf x
  obtain ⟨d,_,hd⟩ := exists_max_image (univ : Finset Digit) t univ_nonempty
  have maxed (i) := hd i (mem_univ _)
  have big : 16*k^2 ≤ t d := by
    have h := sum_le_sum (s := univ) fun i _ ↦ maxed i
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    have tot : ∑ i, t i = n := sum_typeOf x
    have le : n ≤ 4 * t d := tot.symm.le.trans h
    omega
  let M := (t d:ℝ)
  have high : 16 * (k:ℝ)^2 ≤ M := by unfold M; exact_mod_cast big
  have mp : 0 < M := lt_of_lt_of_le (by positivity) high
  have key : M^k ≤ poly S t := by
    have h := single_le_sum (s := S) (f := monoWord t) (fun u _ ↦ monoWord_nonneg t u) (all d)
    simpa only [M,poly,monoWord,prod_const,card_univ,Fintype.card_fin] using h
  have pos : 0 < poly S t := (pow_pos mp k).trans_le key
  refine ⟨pos,?_⟩
  have each (u : Word k) :
      M * (monoWord t u - monoWord (clip t k) u) ≤
        k * ((k:ℝ) * monoWord t u + (M^k - monoWord t u)) := by
    have h := product_loss univ (fun i ↦ (t (u i):ℝ)) (fun i ↦ (clip t k (u i):ℝ))
      M k mp.le (Nat.cast_nonneg k) (by
        intro i
        refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.sub_le _ _),Nat.cast_le.mpr (maxed _),?_⟩
        apply sub_le_iff_le_add.mpr
        unfold clip
        exact_mod_cast (show t (u i) ≤ k + (t (u i)-k) by omega))
    simpa only [monoWord,card_univ,Fintype.card_fin] using h
  have total := sum_le_sum (s := S) fun u _ ↦ each u
  simp only [←mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,test.1] at total
  change M * (poly S t - poly S (clip t k)) ≤
    k * ((k:ℝ) * poly S t + (((3*k+1:ℕ):ℝ)*M^k - poly S t)) at total
  push_cast at total
  apply (mul_le_mul_iff_right₀ mp).mp
  change M * (3/4 * poly S t) ≤ M * poly S (clip t k)
  have bound := mul_le_mul_of_nonneg_right high pos.le
  have comp := mul_le_mul_of_nonneg_left key (show (0:ℝ) ≤ k*(3*(k:ℝ)+1) by positivity)
  linarith only [total,bound,comp]

end
end WeightedChains.DThree.PathPolynomial
