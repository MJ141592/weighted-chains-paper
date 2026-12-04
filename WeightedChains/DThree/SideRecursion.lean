import Mathlib

/-! Nilpotence propagation and injectivity on the upper absolute grades of a
central residue. The highest-vector estimate in the word representation is
the mathematical input to the abstract injectivity theorem. -/

namespace WeightedChains.DThree.SideRecursion
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable {f e c : Module.End R V}

/-- A vanishing double commutator costs at most one step of nilpotence. -/
theorem push_zero (hf : f*e=e*f+c) (hc : Commute f c) {s : ℕ} {v : V}
    (h : (f^s) v=0) : (f^(s+1)) (e v)=0 := by
  induction s generalizing v with
  | zero =>
    have vz : v=0 := by simpa using h
    simp [vz]
  | succ s ih =>
    have hfv : (f^s) (f v)=0 := by simpa only [pow_succ,Module.End.mul_apply] using h
    have step : f (e v)=e (f v)+c v := LinearMap.congr_fun hf v
    have swap : (f^(s+1)) (c v) = c ((f^(s+1)) v) := LinearMap.congr_fun ((hc.pow_left (s+1)).eq) v
    rw [pow_succ,Module.End.mul_apply,step,map_add,ih hfv,swap,h,map_zero,add_zero]

/-- A run of successive absolute grades in a nullvector has the indicated
outer-root nilpotence at its top. -/
theorem propagate (hf : f*e=e*f+c) (hc : Commute f c) (k : ℕ) (v : ℕ → V)
    (start : (f^k) (v 0) = 0)
    (step : ∀ j, (f^k) (v (j+1)) = -e (v j)) (j : ℕ) :
    (f^(j*(k+1)+k)) (v j)=0 := by
  induction j with
  | zero => simpa using start
  | succ j ih =>
    have exp : (j+1)*(k+1)+k = (j*(k+1)+k+1)+k := by ring
    rw [exp,pow_add,Module.End.mul_apply,step,map_neg,push_zero hf hc ih,neg_zero]

/-- Arithmetic contradiction used with any number of frozen coordinates. -/
theorem no_upper_top {k J j t : ℕ} (hk : 2 ≤ k)
    (hj : j < J) (freeze : 3*t < 2*k+5)
    (bound : 2*J*(3*k+1) ≤ 4*(j*(k+1)+k)+3*t-3) : False := by
  have b : 2*J*(3*k+1)+3 ≤ 4*(j*(k+1)+k)+3*t := by omega
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ J by omega)
  subst J
  subst k
  nlinarith only [b, freeze,Nat.zero_le (a*j),Nat.zero_le (a*u),Nat.zero_le j,Nat.zero_le u]

/-- The output in grade zero comes only from the first batch. Subsequent
grades receive both the unit step and the batch from the next input grade. -/
def transfer (k : ℕ) (e f : Module.End R V) (v : ℕ →₀ V) : ℕ → V
  | 0 => (f^k) (v 0)
  | j+1 => e (v j) + (f^k) (v (j+1))

/-- The root-string hypothesis, with t frozen coordinate digits. Here W j
represents physical grade c+(j+1)(3k+1). The inequality clears the
subtractions in the highest-weight bound. -/
def HighestBound (k t : ℕ) (W : ℕ → Submodule R V) (e f : Module.End R V) : Prop :=
  ∀ (j s : ℕ) (x : V), x ∈ W j → x ≠ 0 → e x = 0 → (f^s) x = 0 →
    2*(j+1)*(3*k+1)+3 ≤ 4*s+3*t

/-- All finitely supported upper grades may be used simultaneously. -/
theorem upper_kernel {k t : ℕ} (hk : 2 ≤ k) (freeze : 3*t < 2*k+5)
    (hf : f*e=e*f+c) (hc : Commute f c) (W : ℕ → Submodule R V)
    (highest : HighestBound k t W e f) (v : ℕ →₀ V) (grades : ∀ j, v j ∈ W j)
    (zero : transfer k e f v = 0) : v = 0 := by
  classical
  by_contra nz
  have nonempty := Finsupp.support_nonempty_iff.mpr nz
  let j := v.support.max' nonempty
  have mem : j ∈ v.support := Finset.max'_mem _ _
  have last : v (j+1) = 0 := by
    by_contra hn
    have := Finset.le_max' v.support (j+1) (Finsupp.mem_support_iff.mpr hn)
    change j+1 ≤ j at this
    omega
  have start : (f^k) (v 0) = 0 := congrFun zero 0
  have step (i : ℕ) : (f^k) (v (i+1)) = -e (v i) := by
    have h : e (v i) + (f^k) (v (i+1)) = 0 := congrFun zero (i+1)
    rw [eq_neg_of_add_eq_zero_left h, neg_neg]
  have killed : e (v j) = 0 := by
    have h : e (v j) + (f^k) (v (j+1)) = 0 := congrFun zero (j+1)
    simpa only [last,map_zero,add_zero] using h
  have bound := highest j _ (v j) (grades j) (Finsupp.mem_support_iff.mp mem)
    killed (propagate hf hc k v start step j)
  apply no_upper_top hk (show j < j+1 by omega) freeze
  omega

/-- The graded unit-plus-batch transfer is injective on the upper-side
domain, provided the highest-vector bound holds at each absolute grade. -/
theorem upper_injective {k t : ℕ} (hk : 2 ≤ k) (freeze : 3*t < 2*k+5)
    (hf : f*e=e*f+c) (hc : Commute f c) (W : ℕ → Submodule R V)
    (highest : HighestBound k t W e f) :
    Set.InjOn (transfer k e f) {v : ℕ →₀ V | ∀ j, v j ∈ W j} := by
  intro v hv w hw equal
  apply sub_eq_zero.mp
  apply upper_kernel hk freeze hf hc W highest (v-w)
  · exact fun j ↦ (W j).sub_mem (hv j) (hw j)
  · funext j
    cases j with
    | zero =>
      have h := congrFun equal 0
      simpa only [transfer,Finsupp.sub_apply,map_sub,Pi.zero_apply,sub_eq_zero] using h
    | succ j =>
      have h := congrFun equal (j+1)
      simp only [transfer,Finsupp.sub_apply,map_sub,Pi.zero_apply] at h ⊢
      rw [sub_add_sub_comm,h,sub_self]

end WeightedChains.DThree.SideRecursion
