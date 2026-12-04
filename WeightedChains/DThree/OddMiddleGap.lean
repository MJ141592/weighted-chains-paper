import WeightedChains.DThree.EvenMiddleGap
import WeightedChains.DThree.MiddleReserve

/-! Rank gaps and missed middle edges of labelled antichains in an odd-dimensional cube. -/

namespace WeightedChains.DThree.OddMiddleGap

open WeightedChains.Cube WeightedChains.DThree.Diagonal Finset
open WeightedChains.DThree.Eventual (rank_insert)
noncomputable section

private def K (h : ℕ) : ℝ := 2 * (3*(h : ℝ)+1)^2
private def a (h : ℕ) (j : ℤ) := size (2*h) (3*(h : ℤ)-j)
private def W (h : ℕ) := size (2*h+1) (3*(h : ℤ)+1)
private def V (h : ℕ) := size (2*h+1) (3*(h : ℤ))

private theorem K_pos (h : ℕ) : 0 < K h := by unfold K; positivity

private theorem a_symm (h : ℕ) (j : ℤ) : size (2*h) (3*(h : ℤ)+j) = a h j := by
  unfold a
  rw [← size_symm (2*h) (3*(h : ℤ)-j)]
  congr 1
  push_cast
  ring

private theorem a_down (h : ℕ) (j : ℤ) (hj : 0 ≤ j) : a h (j+1) ≤ a h j := by
  have up := size_up (2*h) (3*(h : ℤ)-(j+1)) (by omega)
  simpa only [a, show 3*(h : ℤ)-(j+1)+1 = 3*(h : ℤ)-j by ring] using up

private theorem a0_pos (h : ℕ) : 0 < a h 0 := by
  simpa [a] using (size_pos (n := 2*h) (r := 3*h) (by omega))

private theorem a0_gap (h : ℕ) : a h 0 ≤ K h * (a h 0 - a h 1) := by
  simpa [a, K] using EvenMiddleGap.middle_gap h

private theorem a1_gap (h : ℕ) : a h 1 ≤ K h * (a h 1 - a h 2) := by
  have cross : a h 2 * a h 0 ≤ a h 1 * a h 1 := by
    have ch := size_cross (2*h) (a := 3*(h : ℤ)-2) (b := 3*(h : ℤ)-1) (by omega)
    simpa only [a, sub_zero, show 3*(h : ℤ)-2+1 = 3*(h : ℤ)-1 by ring, sub_add_cancel] using ch
  apply le_of_mul_le_mul_left _ (a0_pos h)
  calc
    _ ≤ (K h * (a h 0 - a h 1)) * a h 1 :=
      mul_le_mul_of_nonneg_right (a0_gap h) (size_nonneg _ _ : 0 ≤ a h 1)
    _ = K h * (a h 0*a h 1 - a h 1*a h 1) := by ring
    _ ≤ K h * (a h 0*a h 1 - a h 2*a h 0) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left cross _) (K_pos h).le
    _ = _ := by ring

private theorem a0_le_two {h : ℕ} (hh : 0 < h) : a h 0 ≤ 2*a h 1 := by
  have edge := MiddleReserve.adjacent_width (2*h) (3*(h : ℤ))
  push_cast at edge
  have b : 3*(h : ℝ) * a h 0 ≤ 3*(h : ℝ) * (2*a h 1) := by
    dsimp [a]
    simp only [sub_zero]
    linarith only [edge]
  exact le_of_mul_le_mul_left b (by positivity)

private theorem odd_widths (h : ℕ) :
    W h = a h 0 + 2*a h 1 + a h 2 ∧
      W h - V h = a h 1 - a h 3 := by
  have lo := size_step (2*h) (3*(h : ℤ)+1)
  have prev := size_step (2*h) (3*(h : ℤ))
  rw [a_symm h 1] at lo
  simp only [show 3*(h : ℤ)+1-1 = 3*(h : ℤ) by ring,
    show 3*(h : ℤ)+1-2 = 3*(h : ℤ)-1 by ring,
    show 3*(h : ℤ)+1-3 = 3*(h : ℤ)-2 by ring] at lo
  dsimp [a, W, V] at *
  simp only [sub_zero]
  constructor <;> linarith only [lo, prev]

/-- In odd dimension `2h+1≥3`, moving one rank outward from the tied
middle ranks loses at least the fraction `1/(10(3h+1)²)` of their width. -/
theorem odd_middle_gap {h : ℕ} (hh : 0 < h) :
    size (2*h+1) (3*(h : ℤ)+1) ≤ 10 * (3*(h : ℝ)+1)^2 *
      (size (2*h+1) (3*(h : ℤ)+1) - size (2*h+1) (3*(h : ℤ))) := by
  obtain ⟨width, drop⟩ := odd_widths h
  have delta : a h 1 ≤ K h * (a h 1 - a h 3) :=
    (a1_gap h).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (a_down h 2 (by norm_num)) _) (K_pos h).le)
  change W h ≤ 10 * (3*(h : ℝ)+1)^2 * (W h - V h)
  rw [drop]
  calc
    _ ≤ 5 * a h 1 := by
      have lower : a h 2 ≤ a h 1 := a_down h 1 (by norm_num)
      rw [width]
      calc
        _ ≤ 2*a h 1 + 2*a h 1 + a h 1 := add_le_add (add_le_add (a0_le_two hh) le_rfl) lower
        _ = _ := by ring
    _ ≤ 5 * (K h * (a h 1 - a h 3)) := mul_le_mul_of_nonneg_left delta (by norm_num)
    _ = _ := by dsimp [K]; ring

private def D (h : ℕ) (F : Finset (Word (2*h+1))) :=
  W h - total (3*(h : ℤ)+1) (ind F) - total (3*(h : ℤ)+1+1) (ind F)

private def slice (h : ℕ) (F : Finset (Word (2*h+1))) (i : Fin (2*h+1)) (j : Fin 3) :=
  omitted i j.castSucc j.succ (3*(h : ℤ)+1-j.val) F

private theorem direction_bound {h : ℕ} (hh : 2 ≤ h) (F : Finset (Word (2*h+1)))
    (af : antichain F) (i : Fin (2*h+1)) (j : Fin 3) :
    ((slice h F i j).card : ℝ) ≤ K h * D h F := by
  let r := 3*(h : ℤ)+1
  let t := size (2*h) (r-j.val)
  have sym : size (2*h) (r+1) = a h 2 := by
    simpa only [r, show 3*(h : ℤ)+1+1 = 3*(h : ℤ)+2 by ring] using a_symm h 2
  have ratio : t ≤ K h * (t - a h 2) := by
    have center : a h 0 ≤ K h * (a h 0 - a h 2) := (a0_gap h).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (a_down h 1 (by norm_num)) _) (K_pos h).le)
    fin_cases j
    · simpa [t, r, a_symm h 1] using a1_gap h
    · simpa [t, r, a] using center
    · simpa [t, r, a, show 3*(h : ℤ)+1-2 = 3*(h : ℤ)-1 by ring] using a1_gap h
  have pos : 0 < t := by
    have lim := j.isLt
    unfold t
    rw [← Int.toNat_of_nonneg (by dsimp [r]; omega : 0 ≤ r-(j.val : ℤ))]
    apply size_pos
    dsimp [r]
    omega
  have sep : KSeparated (F : Set (Word (2*h+1))) h :=
    fun hx hy le ne ↦ (ne (af hx hy le)).elim
  have flow := omitted_weight_le hh F sep i j.castSucc j.succ rfl
  change (t - size (2*h) (r+1)) * ((slice h F i j).card : ℝ) ≤ t * D h F at flow
  rw [sym] at flow
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg (α := ℝ) (slice h F i j).card),
    mul_le_mul_of_nonneg_left flow (K_pos h).le]

private theorem cover (h : ℕ) (F : Finset (Word (2*h+1))) :
    (missed (3*h+1) F).card ≤ ∑ p : Fin (2*h+1) × Fin 3, (slice h F p.1 p.2).card := by
  classical
  let edge (p : Fin (2*h+1) × Fin 3) (z : Word (2*h)) : Word (2*h+1) × Word (2*h+1) :=
    (p.1.insertNth p.2.castSucc z, p.1.insertNth p.2.succ z)
  let edges (p : Fin (2*h+1) × Fin 3) := (slice h F p.1 p.2).image (edge p)
  have sub : missed (3*h+1) F ⊆ univ.biUnion edges := by
    rintro ⟨x,y⟩ H
    obtain ⟨rx, ry, le, nox, noy⟩ := mem_missed.mp H
    obtain ⟨i, diff⟩ := Function.ne_iff.mp (show x ≠ y from fun eq ↦ by rw [eq, ry] at rx; omega)
    have strict : (x i).val < (y i).val := Fin.lt_def.mp (lt_of_le_of_ne (le i) diff)
    have rank_at (v : Word (2*h+1)) : rank v = (v i).val + rank (i.removeNth v) := by
      have eq := rank_insert i (v i) (i.removeNth v)
      rwa [Fin.insertNth_self_removeNth] at eq
    have ex := rank_at x
    have ey := rank_at y
    have left : i.removeNth x ≤ i.removeNth y := fun k ↦ le (i.succAbove k)
    have same : i.removeNth x = i.removeNth y := by
      by_contra ne
      have less := rank_strictMono left ne
      omega
    have add : (y i).val = (x i).val+1 := by rw [same] at ex; omega
    let j : Fin 3 := ⟨(x i).val, by have := (y i).isLt; omega⟩
    have xa : i.insertNth (α := fun _ ↦ Fin 4) j.castSucc (i.removeNth x) = x :=
      Fin.insertNth_eq_iff.mpr ⟨Fin.ext rfl, rfl⟩
    have ya : i.insertNth (α := fun _ ↦ Fin 4) j.succ (i.removeNth x) = y :=
      Fin.insertNth_eq_iff.mpr ⟨Fin.ext add.symm, same⟩
    refine mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_image.mpr ⟨i.removeNth x, ?_, Prod.ext xa ya⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, xa.symm ▸ nox, ya.symm ▸ noy⟩
    dsimp [j]
    omega
  exact ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (fun p _ ↦ (card_image_le : (edges p).card ≤ (slice h F p.1 p.2).card)))

private theorem peak_bound {h : ℕ} (hh : 2 ≤ h) (F : Finset (Word (2*h+1))) (af : antichain F) :
    ((missed (3*h+1) F).card : ℝ) ≤ 3*(2*(h : ℝ)+1) * K h * D h F := by
  have count := cover h F
  have total := sum_le_sum (s := (univ : Finset (Fin (2*h+1) × Fin 3)))
    (fun p _ ↦ direction_bound hh F af p.1 p.2)
  rw [← Nat.cast_sum, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul] at total
  calc
    _ ≤ ((∑ p : Fin (2*h+1) × Fin 3, (slice h F p.1 p.2).card : ℕ) : ℝ) := by exact_mod_cast count
    _ ≤ _ := total.trans_eq (by push_cast; ring)

private theorem middle_count {n : ℕ} (F : Finset (Word n)) (r : ℕ) :
    total (r : ℤ) (ind F) = ((F.filter (fun x ↦ rank x=r)).card : ℝ) := by
  calc
    _ = ∑ x : Word n, if x ∈ F.filter (fun y ↦ rank y=r) then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hr : rank x=r <;> by_cases hx : x ∈ F <;> simp [ind, hr, hx]
    _ = _ := by rw [sum_ite_mem_eq]; simp

private theorem center_sizes (h : ℕ) :
    0 < W h ∧ V h ≤ W h ∧ size (2*h+1) (3*(h : ℤ)+2) = W h := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [W] using (size_pos (n := 2*h+1) (r := 3*h+1) (by omega))
  · exact size_up (2*h+1) (3*(h : ℤ)) (by omega)
  · have eq := size_symm (2*h+1) (3*(h : ℤ)+1)
    rwa [show 3*((2*h+1 : ℕ) : ℤ)-(3*(h : ℤ)+1) = 3*(h : ℤ)+2 by omega] at eq

private theorem off_middle (h : ℕ) {r : ℤ} (lo : r ≠ 3*(h : ℤ)+1) (hi : r ≠ 3*(h : ℤ)+2) :
    size (2*h+1) r ≤ V h := by
  have rise {s t : ℤ} (le : s ≤ t) (below : t ≤ 3*(h : ℤ)) : size (2*h+1) s ≤ size (2*h+1) t := by
    obtain ⟨i, rfl⟩ := Int.le.dest le
    induction i with
    | zero => simp
    | succ i ih =>
      apply (ih (by omega) (by omega)).trans
      simpa only [Nat.cast_succ, add_assoc] using size_up (2*h+1) (s+i) (by omega)
  by_cases left : r ≤ 3*(h : ℤ)
  · exact rise left le_rfl
  · rw [← size_symm (2*h+1) r]
    exact rise (by omega) le_rfl

private theorem antichain_deficit {h : ℕ} (hh : 2 ≤ h) (F : Finset (Word (2*h+1))) (af : antichain F) :
    D h F ≤ 5*K h * (W h - F.card) := by
  let peak (x : Word (2*h+1)) := rank x=3*h+1 ∨ rank x=3*h+2
  have part : D h F = W h - (F.filter peak).card := by
    have union : (F.filter peak).card =
        (F.filter (fun x ↦ rank x=3*h+1)).card + (F.filter (fun x ↦ rank x=3*h+2)).card := by
      rw [show F.filter peak = F.filter (fun x ↦ rank x=3*h+1) ∪ F.filter (fun x ↦ rank x=3*h+2)
        from filter_or .., card_union_of_disjoint]
      exact disjoint_filter.mpr fun x _ e f ↦ by omega
    have l := middle_count F (3*h+1)
    have u := middle_count F (3*h+2)
    push_cast at l u
    dsimp only [D]
    rw [show 3*(h : ℤ)+1+1 = 3*(h : ℤ)+2 by ring, l, u, union, Nat.cast_add]
    ring
  obtain ⟨wp, vw, tied⟩ := center_sizes h
  have loss := DeepFaces.terminal_loss F af peak (w := W h) (v := V h) (h := D h F)
    wp (size_nonneg ..) vw
    (by
      intro x _ mid
      rcases mid with lo | hi
      · rw [lo]; simp [W]
      · rw [hi]; simpa using tied)
    (by intro x _ no; apply off_middle <;> dsimp [peak] at no <;> omega)
    (by rw [part]; linarith)
  have dp : 0 ≤ D h F := by
    have seen := direction_bound hh F af 0 0
    exact (mul_nonneg_iff_of_pos_left (K_pos h)).mp ((Nat.cast_nonneg _).trans seen)
  have kpos : 0 < 5*K h := mul_pos (by norm_num) (K_pos h)
  have ratio : 1/(5*K h) ≤ (W h - V h)/W h := by
    apply (div_le_div_iff₀ kpos wp).mpr
    have eq : 10*(3*(h : ℝ)+1)^2 = 5*K h := by dsimp [K]; ring
    have gap := odd_middle_gap (h := h) (by omega)
    rw [eq] at gap
    simpa only [one_mul, W, V] using gap.trans_eq (mul_comm _ _)
  rw [mul_comm (5*K h)]
  apply (div_le_iff₀ kpos).mp
  calc
    _ = D h F * (1/(5*K h)) := by ring
    _ ≤ D h F * ((W h - V h)/W h) := mul_le_mul_of_nonneg_left ratio dp
    _ ≤ _ := by rwa [← mul_div_assoc]

/-- In odd dimension `m=2h+1≥5`, the number of missed edges between the two
middle ranks is at most a degree-five factor times the cardinality deficit of
any labelled antichain. -/
theorem missed_edges {h : ℕ} (hh : 2 ≤ h) (F : Finset (Word (2*h+1))) (af : antichain F) :
    ((missed (3*h+1) F).card : ℝ) ≤ 60*(2*(h : ℝ)+1)*(3*(h : ℝ)+1)^4 *
      (size (2*h+1) (3*(h : ℤ)+1) - F.card) := by
  calc
    _ ≤ 3*(2*(h : ℝ)+1)*K h * D h F := peak_bound hh F af
    _ ≤ 3*(2*(h : ℝ)+1)*K h * (5*K h * (W h - F.card)) :=
      mul_le_mul_of_nonneg_left (antichain_deficit hh F af) (by have := K_pos h; positivity)
    _ = _ := by unfold K W; ring

/-- The polynomial bound used for terminal odd-dimensional antichains in the
linear-diagonal argument. -/
theorem terminal_edge_loss {h : ℕ} (hh : 2 ≤ h) (F : Finset (Word (2*h+1))) (af : antichain F) :
    ((missed (3*h+1) F).card : ℝ) ≤ 5*(2*(h : ℝ)+1)^11 *
      (size (2*h+1) (3*(h : ℤ)+1) - F.card) := by
  let m := 2*(h : ℝ)+1
  have mmin : (3 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 3 ≤ 2*h+1)
  have mp : 0 ≤ m := by linarith
  have factor : (960 : ℝ) ≤ 5*m^6 := by
    have pw := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) mmin 6
    norm_num at pw
    linarith
  have coeff : 60*m*(3*(h : ℝ)+1)^4 ≤ 5*m^11 := by
    calc
      _ ≤ 60*m*(2*m)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) h]) 4)
        (by positivity)
      _ = 960*m^5 := by ring
      _ ≤ (5*m^6)*m^5 := mul_le_mul_of_nonneg_right factor (by positivity)
      _ = _ := by ring
  have bound := missed_edges hh F af
  have pos : 0 < 60*(2*(h : ℝ)+1)*(3*(h : ℝ)+1)^4 := by positivity
  have loss := (mul_nonneg_iff_of_pos_left pos).mp ((Nat.cast_nonneg _).trans bound)
  exact bound.trans (mul_le_mul_of_nonneg_right coeff loss)

end
end WeightedChains.DThree.OddMiddleGap
