import WeightedChains.DThree.Diagonal.Band
import WeightedChains.DThree.Diagonal.MiddleEdges

/-! Quantitative control of individual middle-edge directions by the deficit on
the two middle ranks. The estimate applies to arbitrary labelled families. -/

namespace WeightedChains.DThree.Diagonal

open WeightedChains.Cube Finset
open WeightedChains.DThree.Eventual (rank_insert)
noncomputable section

private theorem avg_one {n : ℕ} {r : ℤ} (hr : 0 < size n r) :
    avg (n := n) r (fun _ ↦ 1) = 1 := div_self hr.ne'

private theorem avg_one_sub {n : ℕ} {r : ℤ} (hr : 0 < size n r) (f : Word n → ℝ) :
    avg r (fun x ↦ 1-f x) = 1-avg r f := by
  calc
    _ = avg r (fun _ : Word n ↦ 1) - avg r f := by
      unfold avg total
      rw [← sub_div, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    _ = _ := by rw [avg_one hr]

def omitted {m : ℕ} (i : Fin (m+1)) (d e : Fin 4) (s : ℤ) (B : Finset (Word (m+1))) :
    Finset (Word m) := univ.filter fun x ↦ (rank x : ℤ) = s ∧
    i.insertNth d x ∉ B ∧ i.insertNth e x ∉ B

private theorem insert_order {m : ℕ} (p : Fin (m+1)) {d e : Fin 4} {x y : Word m}
    (hde : d ≤ e) (hxy : x ≤ y) :
    p.insertNth (α := fun _ ↦ Fin 4) d x ≤ p.insertNth (α := fun _ ↦ Fin 4) e y := by
  intro t
  refine Fin.succAboveCases p ?_ (fun b ↦ ?_) t
  · simpa
  · simpa using hxy b

/-- In a chosen coordinate and digit transition, count the uncovered edges by
their remaining word. The coefficient is the exact difference of rank sizes
in the other coordinates. -/
theorem omitted_weight_le {k : ℕ} (hk : 2 ≤ k) (B : Finset (Word (2*k+1)))
    (sep : KSeparated (B : Set (Word (2*k+1))) k) (i : Fin (2*k+1))
    (d e : Fin 4) (hde : e.val = d.val+1) :
    let r : ℤ := 3*(k:ℤ)+1
    let a := size (2*k) (r-d.val)
    let u := size (2*k) (r+1)
    (a-u) * ((omitted i d e (r-d.val) B).card : ℝ) ≤
      a * (size (2*k+1) r - total r (ind B) - total (r+1) (ind B)) := by
  let r : ℤ := 3*(k:ℤ)+1
  let m := 2*k
  let ins (j : Fin 4) (x : Word m) : Word (2*k+1) := i.insertNth j x
  let a (j : Fin 4) := size m (r-j.val)
  let u := size m (r+1)
  let f (j : Fin 4) := avg (r-j.val) (ind B ∘ ins j)
  let g (j : Fin 4) := avg (r+1-j.val) (ind B ∘ ins j)
  have pos (j : Fin 4) : 0 < a j ∧ 0 < size m (r+1-j.val) := by
    have hj := j.isLt
    have hlo : 0 ≤ r-(j.val:ℤ) := by dsimp [r]; omega
    have hhi : r+1-j.val ≤ 3*(m:ℤ) := by dsimp [r,m]; omega
    constructor
    · dsimp [a]; rw [← Int.toNat_of_nonneg hlo]
      apply size_pos; omega
    · rw [← Int.toNat_of_nonneg (by omega : 0 ≤ r+1-j.val)]
      apply size_pos; omega
  have pu : 0 ≤ u := size_nonneg _ _
  have symmetry (s : ℤ) : size m (3*(m:ℤ)-s) = size m s := size_symm _ _
  have h3 : a 3 = u := by
    change size m (r-3) = size m (r+1)
    rw [← symmetry (r+1)]
    congr 1; dsimp [m,r]; omega
  have h2 : a 2 = a 0 := by
    change size m (r-2) = size m (r-0)
    rw [← symmetry (r-0)]
    congr 1; dsimp [m,r]; omega
  have h21 : a 2 ≤ a 1 := by
    have h := size_up m (r-2) (by dsimp [m,r]; omega)
    change size m (r-2) ≤ size m (r-1)
    rwa [show r-2+1=r-1 by omega] at h
  have h32 : a 3 ≤ a 2 := by
    have h := size_up m (r-3) (by dsimp [m,r]; omega)
    change size m (r-3) ≤ size m (r-2)
    rwa [show r-3+1=r-2 by omega] at h
  have cap (j : Fin 4) : 0 ≤ a j-u := by
    fin_cases j
    · change 0 ≤ a 0-u; linarith only [h3,h2,h32]
    · change 0 ≤ a 1-u; linarith only [h3,h32,h21]
    · change 0 ≤ a 2-u; linarith only [h3,h32]
    · change 0 ≤ a 3-u; rw [h3]; simp
  have excl {x y : Word (2*k+1)} (hx : (rank x : ℤ) = r) (hy : (rank y : ℤ) = r+1)
      (hle : x ≤ y) : ind B x ≤ 1-ind B y := by
    have hx' : rank x = 3*k+1 := by dsimp [r] at hx; omega
    have hy' : rank y = 3*k+1+1 := by dsimp [r] at hy; omega
    by_cases bx : x ∈ B
    · simp [ind,bx,excluded_edge_endpoint (by omega : 0 < k) sep hle hx' hy' bx]
    · simp [ind,bx]; split <;> norm_num
  have stay (j : Fin 4) : f j + g j ≤ 1 := by
    have he : r+1-j.val = r-j.val+1 := by omega
    have hp := (pos j).2
    rw [he] at hp
    have h := avg_adjacent m (r-j.val) (ind B ∘ ins j) (fun x ↦ 1-ind B (ins j x))
      (pos j).1 hp (by
        intro x y hx hy hxy
        apply excl (x := ins j x) (y := ins j y) _ _ (insert_order i le_rfl hxy)
        all_goals dsimp [ins]; rw [rank_insert,Nat.cast_add]; omega)
    change avg _ (ind B ∘ ins j) ≤ avg _ (fun x ↦ 1 - (ind B ∘ ins j) x) at h
    rw [avg_one_sub hp,← he] at h
    dsimp only [f,g]; linarith only [h]
  have move (j l : Fin 4) (hl : l.val = j.val+1) :
      (omitted i j l (r-j.val) B).card = a j*(1-f j-g l) := by
    have eqr : r+1-l.val = r-j.val := by omega
    have h (x : Word m) (hx : (rank x : ℤ) = r-j.val) :
        (if ins j x ∉ B ∧ ins l x ∉ B then (1:ℝ) else 0) =
          1-ind B (ins j x)-ind B (ins l x) := by
      have hq := excl (x := ins j x) (y := ins l x)
        (by dsimp [ins]; rw [rank_insert,Nat.cast_add]; omega)
        (by dsimp [ins]; rw [rank_insert,Nat.cast_add]; omega)
        (insert_order i (show j ≤ l by exact Fin.le_def.mpr (by omega)) le_rfl)
      by_cases h1 : ins j x ∈ B <;> by_cases h2 : ins l x ∈ B <;> simp_all [ind]; linarith only [hq]
    change _ = size m (r-j.val)*(1-avg (r-j.val) _-avg (r+1-l.val) _)
    rw [eqr,mul_sub,mul_sub,mul_one,size_mul_avg,size_mul_avg]
    unfold size total
    rw [← sum_sub_distrib,← sum_sub_distrib]
    simp only [omitted,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    apply sum_congr rfl
    intro x _
    by_cases hr : (rank x : ℤ) = r-j.val
    · simpa [hr,ins] using h x hr
    · simp [hr]
  have mv (j l : Fin 4) (hl : l.val=j.val+1) : 0 ≤ 1-f j-g l := by
    have hh := (move j l hl).symm
    exact (mul_nonneg_iff_of_pos_left (pos j).1).mp (hh ▸ Nat.cast_nonneg _)
  have expanded (s : ℤ) : total s (ind B) =
      ∑ j : Fin 4, size m (s-j.val) * avg (s-j.val) (ind B ∘ ins j) := by
    rw [total_split i]; simp_rw [size_mul_avg]; rfl
  have lo : total r (ind B) = a 0*f 0 + a 1*f 1 + a 2*f 2 + a 3*f 3 := by
    rw [expanded,Fin.sum_univ_four]
  have hi : total (r+1) (ind B) = u*g 0 + a 0*g 1 + a 1*g 2 + a 2*g 3 := by
    rw [expanded,Fin.sum_univ_four]
    change size m (r+1-0)*g 0 + size m (r+1-1)*g 1 + size m (r+1-2)*g 2 + size m (r+1-3)*g 3 = _
    dsimp only [u,a]
    norm_num
    ring_nf
  have sz : size (2*k+1) r = a 0 + a 1 + a 2 + a 3 := by
    rw [size_step]; dsimp [a,m]; simp
  let waste (j l : Fin 4) := (a j-u)*(1-f j-g l)
  have non (j l : Fin 4) (hl : l.val=j.val+1) : 0 ≤ waste j l := mul_nonneg (cap j) (mv j l hl)
  have limit : waste d e ≤ size (2*k+1) r-total r (ind B)-total (r+1) (ind B) := by
    have totalWaste : waste 0 1 + waste 1 2 + waste 2 3 ≤
        size (2*k+1) r-total r (ind B)-total (r+1) (ind B) := by
      rw [sz,lo,hi]
      dsimp [waste]
      rw [h3]
      nlinarith only [mul_nonneg pu (sub_nonneg.mpr (stay 0)),mul_nonneg pu (sub_nonneg.mpr (stay 1)),
        mul_nonneg pu (sub_nonneg.mpr (stay 2)),mul_nonneg pu (sub_nonneg.mpr (stay 3))]
    have h01 := non 0 1 rfl
    have h12 := non 1 2 rfl
    have h23 := non 2 3 rfl
    have cases : (d=0 ∧ e=1) ∨ (d=1 ∧ e=2) ∨ (d=2 ∧ e=3) := by
      simp only [Fin.ext_iff]
      change (d.val=0 ∧ e.val=1) ∨ (d.val=1 ∧ e.val=2) ∨ (d.val=2 ∧ e.val=3)
      have := e.isLt
      omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      linarith only [h01,h12,h23,totalWaste]
  change (a d-u)*_ ≤ a d*_
  rw [move d e hde]
  calc
    _ = a d*waste d e := by dsimp [waste]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left limit (pos d).1.le

end
end WeightedChains.DThree.Diagonal
