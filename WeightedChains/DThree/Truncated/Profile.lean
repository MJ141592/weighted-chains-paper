import WeightedChains.DThree.CappedTails
import WeightedChains.DThree.Diagonal.OrbitAverage

/-! Digit-count polynomials and their action on coordinate averages. -/

namespace WeightedChains.DThree.Truncated
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.PathPolynomial
open WeightedChains.DThree.Diagonal (orbitSum orbitSum_same_type)
open Finset
noncomputable section

abbrev Poly := AddMonoidAlgebra ℕ (Digit → ℕ)
def X (a : Digit) : Poly := AddMonoidAlgebra.single (fun b ↦ if a=b then 1 else 0) 1
def mon {n : ℕ} (u : Word n) : Poly := ∏ i, X (u i)

theorem mon_cons {n : ℕ} (a : Digit) (u : Word n) :
    mon (Fin.cons a u : Word (n+1)) = X a*mon u := by simp [mon,Fin.prod_univ_succ]

theorem mon_type {n : ℕ} (u : Word n) : mon u = AddMonoidAlgebra.single (typeOf u) 1 := by
  induction n with
  | zero =>
    have e : typeOf u = 0 := by funext b; simp [typeOf]
    simp [mon,e,AddMonoidAlgebra.one_def]
  | succ n ih =>
    obtain ⟨⟨a,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) ↦ Digit)).surjective u
    change mon (Fin.cons a v : Word (n+1)) = _
    rw [mon_cons,ih,X,AddMonoidAlgebra.single_mul_single,one_mul]
    congr 1
    funext b
    change (if a=b then 1 else 0) + typeOf v b = typeOf (Fin.cons a v : Word (n+1)) b
    simp only [typeOf,card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

def letters : Poly := X 0+X 1+X 2+X 3
def middle : Poly := X 1+X 2
def pair : Poly := X 0*X 3
def pathPoly (j : ℕ) : Poly := basic (X 0) (X 1) (X 2) (X 3) j

theorem all_words (n : ℕ) : ∑ u : Word n, mon u = letters^n := by
  induction n with
  | zero => simp [mon]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ Digit)).sum_comp mon,Fintype.sum_prod_type]
    change (∑ a : Digit, ∑ v : Word n, mon (Fin.cons a v : Word (n+1))) = _
    simp_rw [mon_cons,← mul_sum,ih]
    rw [← sum_mul,Fin.sum_univ_four,pow_succ']
    rfl

def middleWord {s : ℕ} (u : Cube s 1) : Word s := fun i ↦ ⟨1+(u i).val,by have := (u i).isLt; omega⟩

theorem middle_rank {s : ℕ} (u : Cube s 1) : rank (middleWord u) = s+rank u := by
  simp [rank,middleWord,sum_add_distrib]

theorem middle_words (s : ℕ) : ∑ u : Cube s 1, mon (middleWord u) = middle^s := by
  induction s with
  | zero => simp [mon]
  | succ s ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (s+1) ↦ Fin 2)).sum_comp (fun u ↦ mon (middleWord u)),
      Fintype.sum_prod_type]
    have e (a : Fin 2) (u : Cube s 1) :
        middleWord (Fin.cons a u : Cube (s+1) 1) =
          Fin.cons (⟨1+a.val,by omega⟩ : Digit) (middleWord u) := by
      funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [middleWord]
    change (∑ a : Fin 2, ∑ u : Cube s 1, mon (middleWord (Fin.cons a u : Cube (s+1) 1))) = _
    simp_rw [e,mon_cons,← mul_sum,ih]
    rw [← sum_mul,Fin.sum_univ_two,pow_succ']
    rfl

theorem mon_append {a b : ℕ} (u : Word a) (v : Word b) :
    mon (Fin.append u v) = mon u*mon v := by simp [mon,Fin.prod_univ_add]

def paired (t : ℕ) : Word (t+t) := Fin.append (fun _ : Fin t ↦ 0) (fun _ : Fin t ↦ 3)
theorem paired_rank (t : ℕ) : rank (paired t) = 3*t := by
  rw [show rank (paired t) = rank (fun _ : Fin t ↦ (0 : Digit)) + rank (fun _ : Fin t ↦ (3 : Digit)) from (standard t t).rank_eq _ _]
  simp [rank,Nat.mul_comm]
theorem paired_mon (t : ℕ) : mon (paired t) = pair^t := by
  rw [paired,mon_append]
  simp [mon,pair,mul_pow]

/-- Sequentially fill the active digits from left to right. -/
def seq (j h : ℕ) : Word j := fun i ↦ ⟨min 3 (h-3*i.val),by omega⟩

theorem seq_mono {j p q : ℕ} (h : p ≤ q) : seq j p ≤ seq j q := by
  intro i; change min 3 _ ≤ min 3 _; exact min_le_min_left _ (Nat.sub_le_sub_right h _)

private theorem seq_first (j h : ℕ) (sm : h ≤ 3) :
    seq (j+1) h = Fin.cons (⟨h,by omega⟩ : Digit) (fun _ ↦ 0) := by
  funext i
  refine Fin.cases ?_ (fun t ↦ ?_) i
  · apply Fin.ext; simp [seq,sm]
  · apply Fin.ext; simp [seq]; omega

private theorem seq_rest (j h : ℕ) :
    seq (j+1) (3+h) = Fin.cons 3 (seq j h) := by
  funext i
  refine Fin.cases ?_ (fun t ↦ ?_) i
  · apply Fin.ext; simp [seq]
  · apply Fin.ext; simp [seq]; omega

theorem seq_rank (j h : ℕ) (lim : h ≤ 3*j) : rank (seq j h) = h := by
  induction j generalizing h with
  | zero =>
    have eq : h = 0 := by omega
    simp [rank,eq]
  | succ j ih =>
    by_cases sm : h ≤ 3
    · rw [seq_first _ _ sm]
      simp [rank,Fin.sum_univ_succ]
    · have e : h = 3+(h-3) := by omega
      conv_lhs => rw [e,seq_rest]
      rw [show rank (Fin.cons 3 (seq j (h-3)) : Word (j+1)) = 3+rank (seq j (h-3)) by
        simp [rank,Fin.sum_univ_succ],ih _ (by omega)]
      omega

private theorem basic_peel (x a b z : Poly) (j : ℕ) :
    basic x a b z (j+1) = (x+a+b)*x^j + z*basic x a b z j := by
  cases j with
  | zero => simp [basic,homogeneous]; ring
  | succ j => simp only [basic,homogeneous,pow_succ]; ring

theorem seq_profile (j : ℕ) :
    ∑ h ∈ range (3*j+1), mon (seq j h) = pathPoly j := by
  induction j with
  | zero => simp [mon,pathPoly,basic]
  | succ j ih =>
    rw [show 3*(j+1)+1=3+(3*j+1) by omega,sum_range_add]
    simp_rw [seq_rest,mon_cons,← mul_sum,ih]
    have front (h : ℕ) (sm : h < 3) :
        mon (seq (j+1) h) = X ⟨h,Nat.lt_succ_of_lt sm⟩*(X 0)^j := by
      rw [seq_first _ _ (by omega),mon_cons]; simp [mon]
    rw [show (∑ h ∈ range 3, mon (seq (j+1) h)) =
      (X 0+X 1+X 2)*(X 0)^j by
        simp only [sum_range_succ,range_zero,sum_empty,zero_add,front 0 (by omega),
          front 1 (by omega),front 2 (by omega),add_mul]; rfl]
    exact (basic_peel ..).symm

/-- Evaluation on a digit type averages over all labelled coordinate permutations. -/
def value {n : ℕ} (F : Finset (Word n)) (t : Digit → ℕ) : ℕ :=
  if h : ∃ x : Word n, typeOf x = t then orbitSum F h.choose else 0

theorem value_type {n : ℕ} (F : Finset (Word n)) (x : Word n) : value F (typeOf x) = orbitSum F x := by
  unfold value
  split_ifs with h
  · exact orbitSum_same_type F (congrFun h.choose_spec)
  · exact False.elim (h ⟨x,rfl⟩)

def score {n : ℕ} (F : Finset (Word n)) : Poly →+ ℕ where
  toFun p := ∑ t ∈ univ.image (@typeOf n 3), p.coeff t * value F t
  map_zero' := by simp
  map_add' p q := by simp [AddMonoidAlgebra.coeff_add,add_mul,sum_add_distrib]

theorem score_mon {n : ℕ} (F : Finset (Word n)) (u : Word n) : score F (mon u) = orbitSum F u := by
  classical
  change (∑ t ∈ univ.image (@typeOf n 3), (mon u).coeff t * value F t) = _
  rw [mon_type]
  have mem : typeOf u ∈ univ.image (@typeOf n 3) := mem_image.mpr ⟨u,mem_univ _,rfl⟩
  simp [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_mul,mem,value_type]

end
end WeightedChains.DThree.Truncated
