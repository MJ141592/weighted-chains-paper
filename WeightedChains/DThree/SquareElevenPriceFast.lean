import WeightedChains.DThree.SquareElevenTables
import WeightedChains.DThree.SquareElevenFaceRows

/-! Check the packed face certificate one strip at a time. The radix expansion
lemma recovers each exterior polynomial from its support and coefficient bounds. -/

namespace WeightedChains.DThree.SquareElevenPriceFast
open SquareElevenFace
open SquareTenRows (rowSum allIndices allIndices_iff mult4)

set_option maxRecDepth 4096

def stripBase : ℕ := base^122

def strip (v b : ℕ) := v / stripBase^b % stripBase

def digit (s c : ℕ) := s / base^c % base

private theorem digit_strip (v b c : ℕ) (hc : c < 122) :
    digit (strip v b) c = entry v b c := by
  have eq : base^122 = base^c * base^(122-c) := by rw [← pow_add]; congr 1; omega
  have dvd : base ∣ base^(122-c) := dvd_pow_self base (by omega)
  have keep (x : ℕ) : x % stripBase / base^c % base = x / base^c % base := by
    rw [stripBase, eq, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd]
  rw [digit, strip, keep]
  simp only [entry, Nat.shiftRight_eq_div_pow, stripBase, base, FibreConvolution.base, ← pow_mul]

private theorem digits_sum (q v n : ℕ) :
    rowSum (fun j ↦ (v / q^j % q) * q^j) n = v % q^n := by
  induction n with
  | zero => simp [rowSum, Nat.mod_one]
  | succ n ih => rw [rowSum, ih, pow_succ, Nat.mod_mul, Nat.mul_comm (v / q^n % q)]

/-- Multiplication by powers in this polynomial can reduce directly on numerals. -/
def packed (n a : ℕ) (w : ℕ → ℕ → ℕ → ℕ) :=
  if a ≤ n then rowSum (fun b ↦
    rowSum (fun c ↦ w a b c * 2^(radixBits*c)) (n-a-b+1) *
      2^(radixBits*122*b)) (n-a+1) else 0

def packedProduct (raw : ℕ → ℕ) (a : ℕ) :=
  rowSum (fun i ↦ if i ≤ a then packed 11 i active * raw (a-i) else 0) 12

theorem packedProduct_eq (raw : ℕ → ℕ) (a : ℕ) : packedProduct raw a = product raw a := by
  simp only [packedProduct, product, packed, encode, Nat.shiftLeft_eq_mul_pow]

def extent (v a : ℕ) : Bool :=
  if a ≤ 110 then Nat.blt v (stripBase^(110-a+1)) else v == 0

def exteriorStrip (a b s : ℕ) : Bool :=
  Nat.blt s (base^(110-a-b+1)) &&
    allIndices (fun c ↦ Nat.blt (digit s c) (2^300)) (110-a-b+1)

def priceStrip (a b p e : ℕ) : Bool := allIndices (fun c ↦
  let r := (b + 2*c + 3*(121-a-b-c)) % 34
  let target := scale * mult4 121 a b c
  let covered := digit p c + digit e c
  if r = 11 ∨ r = 12 then Nat.ble target covered else Nat.blt target covered) (121-a-b+1)

private theorem recover {raw : ℕ → ℕ} {a : ℕ} (bound : extent (raw a) a = true)
    (rows : ∀ b < 110-a+1, exteriorStrip a b (strip (raw a) b) = true) :
    encode 110 a (fun i b c ↦ entry (raw i) b c) = raw a := by
  by_cases h : a ≤ 110
  · rw [encode, if_pos h]
    have small := Nat.blt_eq.mp (by simpa only [extent, if_pos h] using bound)
    conv_rhs => rw [← Nat.mod_eq_of_lt small, ← digits_sum]
    rw [SquareTenRows.rowSum_eq, SquareTenRows.rowSum_eq]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' := Finset.mem_range.mp hb
    have top := (Bool.and_eq_true_iff.mp (rows b hb')).1
    have smallStrip := Nat.blt_eq.mp top
    have row : rowSum (fun c ↦ entry (raw a) b c <<< (radixBits*c)) (110-a-b+1) =
        strip (raw a) b := by
      rw [← Nat.mod_eq_of_lt smallStrip, ← digits_sum]
      rw [SquareTenRows.rowSum_eq, SquareTenRows.rowSum_eq]
      apply Finset.sum_congr rfl
      intro c hc
      have hc' := Finset.mem_range.mp hc
      rw [← digit_strip _ _ _ (by omega), Nat.shiftLeft_eq_mul_pow]
      simp only [digit, base, FibreConvolution.base, ← pow_mul]
    rw [row, Nat.shiftLeft_eq_mul_pow]
    simp only [strip, stripBase, base, FibreConvolution.base, ← pow_mul]
  · simpa only [encode, if_neg h] using (beq_iff_eq.mp (by simpa only [extent, if_neg h] using bound)).symm

theorem of_strips (raw extra : ℕ → ℕ) (a v e p : ℕ) (hv : raw a = v) (he : extra a = e)
    (hp : packedProduct raw a = p) (size : extent v a = true)
    (ext : allIndices (fun b ↦ exteriorStrip a b (strip v b)) (110-a+1) = true)
    (cost : allIndices (fun b ↦ priceStrip a b (strip p b) (strip e b)) (121-a+1) = true) :
    checked raw extra a = true := by
  subst v
  subst e
  rw [packedProduct_eq] at hp
  subst p
  have extRows := (allIndices_iff ..).mp ext
  have costRows := (allIndices_iff ..).mp cost
  simp only [checked, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨recover size extRows, ?_⟩, ?_⟩
  · apply (allIndices_iff ..).mpr
    intro b hb
    have hs := (Bool.and_eq_true_iff.mp (extRows b hb)).2
    apply (allIndices_iff ..).mpr
    intro c hc
    have cell := (allIndices_iff ..).mp hs c hc
    rw [digit_strip _ _ _ (by omega)] at cell
    exact cell
  · apply (allIndices_iff ..).mpr
    intro b hb
    apply (allIndices_iff ..).mpr
    intro c hc
    have cell := (allIndices_iff ..).mp (costRows b hb) c hc
    change (if _ then Nat.ble _ (digit _ c + digit _ c)
      else Nat.blt _ (digit _ c + digit _ c)) = true at cell
    rw [digit_strip _ _ _ (by omega), digit_strip _ _ _ (by omega)] at cell
    exact cell

end WeightedChains.DThree.SquareElevenPriceFast
