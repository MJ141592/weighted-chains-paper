import WeightedChains.DThree.FibreConvolutionDefs

/-! Small, reducible integer evaluations for the 101 slices of the square
certificate. Only the exterior data is supplied by the certificate. -/
namespace WeightedChains.DThree.SquareTenRows
open WeightedChains.DThree.FibreTypes WeightedChains.DThree.FibreConvolution Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] profiles

def rowSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rowSum f n + f n

def allIndices (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allIndices f n && f n

theorem rowSum_eq (f : ℕ → ℕ) (n : ℕ) : rowSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [rowSum]
  | succ n ih => rw [rowSum,ih,sum_range_succ]

theorem allIndices_iff (f : ℕ → Bool) (n : ℕ) : allIndices f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allIndices]
  | succ n ih =>
    rw [allIndices,Bool.and_eq_true,ih]; constructor
    · rintro ⟨lo,top⟩ i hi; rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact lo i h
      · exact top
    · intro h; exact ⟨fun i hi ↦ h i (by omega),h n (by omega)⟩

def mult4 (n a b c : ℕ) := n.factorial /
  (a.factorial * b.factorial * c.factorial * (n-a-b-c).factorial)

def active (i j l : ℕ) := mult4 10 i j l * (common / localWidth (j+2*l+3*(10-i-j-l)))

/-- Two right shifts keep the intermediate number small on repeated reads
of the same strip. -/
def entry (v b c : ℕ) := ((v >>> (radixBits*101*b)) >>> (radixBits*c)) % base

def exterior (raw : ℕ → ℕ) (t : Counts) : ℕ := entry (raw (t 0)) (t 1) (t 2)

def encode (n a : ℕ) (w : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  if a≤n then rowSum (fun b ↦
    (rowSum (fun c ↦ w a b c <<< (radixBits*c)) (n-a-b+1)) <<< (radixBits*101*b)) (n-a+1)
  else 0

def product (raw : ℕ → ℕ) (a : ℕ) := rowSum (fun i ↦ if i≤a then
  encode 10 i active * raw (a-i) else 0) 11

def smallEntries (raw : ℕ → ℕ) (a : ℕ) :=
  allIndices (fun b ↦ allIndices (fun c ↦ Nat.blt (entry (raw a) b c) (2^262)) (90-a-b+1)) (90-a+1)

def signs (v a : ℕ) := allIndices (fun b ↦
  let strip := v >>> (radixBits*101*b)
  allIndices (fun c ↦
    let r := b+2*c+3*(100-a-b-c)
    let target := mult4 100 a b c * denominator * common
    let coeff := (strip >>> (radixBits*c)) % base
    if r%31=26 then Nat.ble coeff target else Nat.blt target coeff) (100-a-b+1)) (100-a+1)

/-- A single slice compares its exterior data, its coefficient bound and its
strict sign inequalities. The input supplies no comparison thresholds. -/
def checked (raw : ℕ → ℕ) (a : ℕ) : Bool :=
  (encode 90 a (fun i b c ↦ entry (raw i) b c) == raw a) &&
  smallEntries raw a && signs (product raw a) a

theorem entry_eq (v b c : ℕ) :
    entry v b c = v / base^(101*b+c) % base := by
  simp only [entry,base,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    ← pow_add,← pow_mul,Nat.mul_add,Nat.mul_assoc]

theorem multinomial_quad {n a b c : ℕ} (valid : a+b+c≤n) :
    Nat.multinomial univ (quad a b c (n-a-b-c))=mult4 n a b c := by
  simp only [Nat.multinomial,Fin.sum_univ_four,Fin.prod_univ_four,quad,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  have eq : a+b+c+(n-a-b-c)=n := by omega
  simp [mult4,eq]

/-- The fixed first digit leaves a triangular two-index sum. -/
theorem slice_eq_encode (n a : ℕ) (w : Counts → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (same : ∀ i j l, i+j+l≤n → w (quad i j l (n-i-j-l))=f i j l) :
    slice n a w=encode n a f := by
  rw [FibreConvolution.slice,sum_profiles]
  by_cases h : a≤n
  · rw [encode,if_pos h,sum_eq_single_of_mem a (mem_range.mpr (by omega))]
    · simp only [quad,Matrix.cons_val_zero,if_true,rowSum_eq,Nat.shiftLeft_eq_mul_pow,
        sum_mul]
      apply sum_congr rfl; intro j hj; apply sum_congr rfl; intro l hl
      have hj' := mem_range.mp hj; have hl' := mem_range.mp hl
      have m := same a j l (by omega)
      simp only [quad] at m
      rw [m]
      change base^(101*j+l)*f a j l = f a j l*2^(radixBits*l)*2^(radixBits*101*j)
      simp only [base,← pow_mul,pow_add,Nat.mul_assoc]
      ring
    · intro i _ ne
      simp [quad,ne]
  · rw [encode,if_neg h]; apply sum_eq_zero; intro i hi
    have ne : i≠a := by have := mem_range.mp hi; omega
    simp [quad,ne]

theorem checked_product {raw : ℕ → ℕ} (ok : ∀ a ≤ 100, checked raw a=true) (a : ℕ) (ha : a≤100) :
    product raw a=multiply a (exterior raw) := by
  rw [product,rowSum_eq,multiply]
  apply sum_congr rfl; intro i _; by_cases le : i≤a
  · simp only [le,if_true]
    rw [slice_eq_encode 10 i activeWeight active (fun i j l H ↦ by
      rw [activeWeight,multinomial_quad H]; rfl)]
    have test := ok (a-i) (by omega)
    simp only [checked,Bool.and_eq_true,beq_iff_eq] at test
    exact congrArg (encode 10 i active * ·) (test.1.1.symm.trans
      (slice_eq_encode 90 (a-i) (exterior raw) (fun i b c ↦ entry (raw i) b c)
        (fun _ _ _ _ ↦ rfl)).symm)
  · simp [le]

end WeightedChains.DThree.SquareTenRows
