import WeightedChains.DThree.PathPolynomial.Dual
import WeightedChains.DThree.PathPolynomial.Data

/-! The finite inequalities use only nonnegative integer arithmetic on digit counts. -/

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section

private def matrix : Array ℕ := #[8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 4, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 0, 0, 8, 8, 0, 4, 4, 4, 4, 4, 4, 0, 4, 0, 4, 4, 4, 0, 0, 0, 4, 4, 4, 4, 0, 0, 8, 0, 8, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 4, 4, 0, 4, 0, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8]

private def coeff (a b : Digit) (t : Fin 5) : ℕ := matrix[5*(4*a.val+b.val)+t.val]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem matrix_correct : ∀ a b t, incidence t (a,b) = coeff a b t := by
  intro a b t; fin_cases a <;> fin_cases b <;> fin_cases t <;> rfl

private def sum4 (f : Digit → ℕ) := f 0 + f 1 + f 2 + f 3

private def sum5 (f : Fin 5 → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4

private theorem sum_five (f : Fin 5 → ℕ) : ∑ i, f i = sum5 f := by
  simp [Fin.sum_univ_succ,sum5]; omega

private def localValue (n : ℕ) (z : Counts) (a b : Digit) :=
  sum5 fun j ↦ coeff a b j * certificate n z j

private theorem localValue_eq (n : ℕ) (z : Counts) (a b : Digit) :
    charges (certificate n) z a b = localValue n z a b := by
  simp only [charges,matrix_correct,sum_five,localValue]

private def value (n : ℕ) (t : Counts) : ℕ :=
  sum4 fun a ↦ sum4 fun b ↦
    let pairs := t a * (t b - (if a=b then 1 else 0))
    if pairs=0 then 0 else pairs * localValue n (remove t a b) a b

private theorem value_eq (n : ℕ) (t : Counts) :
    score (charges (certificate n)) t = value n t := by
  have pair (a b : ℕ) : (if a=0 then 0 else a*b) = a*b := by split <;> simp_all
  simp only [value,pair,score,localValue_eq,sum4,Fin.sum_univ_four]

private def four (a b c d : ℕ) : Counts := ![a,b,c,d]

/-- The unordered square cell determines which of the five traces can visit it. -/
private def visit (kind : ℕ) (row : ℕ) : ℕ :=
  let a := unpack row 0
  let b := unpack row 1
  let c := unpack row 2
  let d := unpack row 3
  let e := unpack row 4
  match kind with
  | 0 => 8*(a+b+c+d+e)
  | 1 => 4*(a+b+c+d+e)
  | 2 => 4*(a+b+c)
  | 3 => 4*a
  | 4 => 8*(d+e)
  | 5 => 4*(b+c+d+e)
  | 6 => 4*(a+b+d)
  | _ => 8*(c+e)

private def kinds (a b : Digit) : ℕ :=
  (![![0,1,2,3], ![1,4,5,6], ![2,5,7,1], ![3,6,1,0]] : Digit → Digit → ℕ) a b

private theorem local_visit (n : ℕ) (z : Counts) (a b : Digit) :
    localValue n z a b = visit (kinds a b) (packedRow n z) := by
  fin_cases a <;> fin_cases b <;>
    simp only [localValue,sum5,certificate] <;>
    norm_num [coeff,matrix,kinds,visit] <;> ring

private def contribution (pairs kind n a b c : ℕ) : ℕ :=
  if pairs = 0 then 0 else pairs * visit kind (packedAt n a b c)

private theorem contribution_eq (pairs kind n a b c : ℕ) :
    contribution pairs kind n a b c = pairs * visit kind (packedAt n a b c) := by
  unfold contribution
  split <;> simp_all

/-- One lookup per unordered pair of active digits. The fourth outside count
is determined by the dimension and the first three counts. -/
private def fastValue (n a b c d : ℕ) : ℕ :=
  contribution (a*(a-1)) 0 n (a-2) b c +
  contribution (2*a*b) 1 n (a-1) (b-1) c +
  contribution (2*a*c) 2 n (a-1) b (c-1) +
  contribution (2*a*d) 3 n (a-1) b c +
  contribution (b*(b-1)) 4 n a (b-2) c +
  contribution (2*b*c) 5 n a (b-1) (c-1) +
  contribution (2*b*d) 6 n a (b-1) c +
  contribution (c*(c-1)) 7 n a b (c-2) +
  contribution (2*c*d) 1 n a b (c-1) +
  contribution (d*(d-1)) 0 n a b c

private theorem fastValue_eq (n a b c d : ℕ) :
    value n (four a b c d) = fastValue n a b c d := by
  have skip (v w : ℕ) : (if v=0 then 0 else v*w) = v*w := by split <;> simp_all
  simp only [value, sum4, skip, local_visit, packedRow, fastValue, contribution_eq, remove]
  simp only [Nat.sub_sub]
  change (a*(a-1)*visit 0 (packedAt n (a-2) b c) + a*b*visit 1 (packedAt n (a-1) (b-1) c) + a*c*visit 2 (packedAt n (a-1) b (c-1)) + a*d*visit 3 (packedAt n (a-1) b c)) +
    (b*a*visit 1 (packedAt n (a-1) (b-1) c) + b*(b-1)*visit 4 (packedAt n a (b-2) c) + b*c*visit 5 (packedAt n a (b-1) (c-1)) + b*d*visit 6 (packedAt n a (b-1) c)) +
    (c*a*visit 2 (packedAt n (a-1) b (c-1)) + c*b*visit 5 (packedAt n a (b-1) (c-1)) + c*(c-1)*visit 7 (packedAt n a b (c-2)) + c*d*visit 1 (packedAt n a b (c-1))) +
    (d*a*visit 3 (packedAt n (a-1) b c) + d*b*visit 6 (packedAt n a (b-1) c) + d*c*visit 1 (packedAt n a b (c-1)) + d*(d-1)*visit 0 (packedAt n a b c)) = _
  ring

def validType (n a b c : ℕ) : Bool :=
  let d := n-a-b-c
  let v := fastValue n a b c d
  let phase := (b+2*c+3*d)%7
  let middle := (3*n/2)%7
  Nat.ble (threshold n) v && (phase != middle || v == threshold n) &&
    (n != 12 || Nat.ble (249*v) (250*threshold n)) &&
    (n != 2 || phase == middle || Nat.blt (threshold n) v)

def checkRow (n a : ℕ) : Bool :=
  (List.range (n-a+1)).all fun b ↦ (List.range (n-a-b+1)).all fun c ↦ validType n a b c

def check (n : ℕ) : Bool := (List.range (n+1)).all (checkRow n)

theorem check_of_rows (n : ℕ) (rows : ∀ a : Fin (n+1), checkRow n a.val = true) : check n = true :=
  List.all_eq_true.mpr fun a ha ↦ rows ⟨a,List.mem_range.mp ha⟩

private theorem counts_rank {n : ℕ} (x : Word n) :
    rank x = typeOf x 1 + 2*typeOf x 2 + 3*typeOf x 3 := by
  have h := sum_digits x (fun a ↦ (a.val : ℝ))
  change (∑ i, ((x i).val : ℝ)) = ∑ a : Fin 4, (typeOf x a : ℝ) * (a.val : ℝ) at h
  rw [Fin.sum_univ_four] at h
  norm_num at h
  unfold rank
  exact_mod_cast (by linarith only [h] : (∑ i, (((x i).val : ℕ) : ℝ)) =
    typeOf x 1 + 2*(typeOf x 2 : ℝ) + 3*(typeOf x 3 : ℝ))

theorem checked_word {n : ℕ} (hc : check n = true) (x : Word n) :
    let v := score (charges (certificate n)) (typeOf x)
    let mid := rank x % 7 = (3*n/2)%7
    threshold n ≤ v ∧ (mid → v = threshold n) ∧
      (n=12 → 249*v ≤ 250*threshold n) ∧ (n=2 → ¬mid → threshold n < v) := by
  have h := sum_typeOf x
  change (∑ d : Digit, typeOf x d) = n at h
  rw [Fin.sum_univ_four] at h
  have ha := List.all_eq_true.mp hc (typeOf x 0) (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha (typeOf x 1) (List.mem_range.mpr (by omega))
  have hh := List.all_eq_true.mp hb (typeOf x 2) (List.mem_range.mpr (by omega))
  have hd : n-typeOf x 0-typeOf x 1-typeOf x 2 = typeOf x 3 := by omega
  have hf : four (typeOf x 0) (typeOf x 1) (typeOf x 2) (typeOf x 3) = typeOf x := by
    funext j; fin_cases j <;> rfl
  simp only [validType,hd,← fastValue_eq,hf,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq, Nat.blt_eq,
    bne_iff_ne,beq_iff_eq] at hh
  simp only [value_eq,counts_rank]
  tauto

end
end WeightedChains.DThree.PathPolynomial
