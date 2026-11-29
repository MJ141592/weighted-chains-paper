import WeightedChains.DThree.Diagonal.Normalized

/-! The central band is an antichain. Its deficit pays for members off the peak. -/

namespace WeightedChains.DThree.Diagonal

open WeightedChains.Cube Finset

noncomputable section

def ind {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℝ := if x ∈ S then 1 else 0

theorem size_pos {n r : ℕ} (hr : r ≤ 3*n) : 0 < size n r := by
  have hb : rank (⊥ : Cube n 3) = 0 := by change (∑ _ : Fin n, (0 : ℕ)) = 0; simp
  have ht : rank (⊤ : Cube n 3) = 3*n := by
    change (∑ _ : Fin n, (3 : ℕ)) = 3*n
    simp [Nat.mul_comm]
  obtain ⟨x,_,_,hx⟩ := exists_at_offset (bot_le : (⊥ : Cube n 3) ≤ ⊤) r (by omega)
  rw [hb,zero_add] at hx
  simpa [hx] using size_pos_of_word x

private theorem avg_sub {n : ℕ} (r : ℤ) (f g : Cube n 3 → ℝ) :
    avg r (fun x ↦ f x - g x) = avg r f - avg r g := by
  unfold avg total
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp

def antichain {n : ℕ} (S : Finset (Cube n 3)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≤ y → x = y

/-- The Lubell sum of every labelled antichain in a product of four-element chains. -/
theorem lym {n : ℕ} (S : Finset (Cube n 3)) (hS : antichain S) :
    ∑ x ∈ S, (1:ℝ)/size n (rank x) ≤ 1 := by
  classical
  let up : Cube n 3 → ℝ := fun x ↦ if ∃ z ∈ S, z ≤ x then 1 else 0
  have start (x : Cube n 3) : ind S x ≤ up x := by
    by_cases hx : x ∈ S
    · simp [ind,up,hx,show ∃ z ∈ S, z ≤ x from ⟨x,hx,le_rfl⟩]
    · simp [ind,up,hx]; split <;> norm_num
  have step (r : ℕ) (hr : r < 3*n) :
      avg r up + avg (r+1) (ind S) ≤ avg (r+1) up := by
    have h := avg_adjacent n r up (fun x ↦ up x-ind S x)
      (size_pos (by omega)) (by exact_mod_cast size_pos (n := n) (r := r+1) (by omega)) (by
        intro x y hx hy hxy
        by_cases ha : ∃ z ∈ S, z ≤ x
        · obtain ⟨z,hz,hzx⟩ := ha
          have hy' : y ∉ S := by
            intro hys
            have he := hS hz hys (hzx.trans hxy)
            have hzw := rank_mono hzx
            rw [he] at hzw
            omega
          simp [up,ind,hy',show ∃ t ∈ S, t ≤ x from ⟨z,hz,hzx⟩,
            show ∃ t ∈ S, t ≤ y from ⟨z,hz,hzx.trans hxy⟩]
        · have hx0 : up x = 0 := if_neg ha
          linarith [start y])
    rw [avg_sub] at h
    linarith
  have bound (r : ℕ) (hr : r ≤ 3*n) :
      ∑ j ∈ range (r+1), avg j (ind S) ≤ avg r up := by
    induction r with
    | zero => simpa using (avg_mono (r := 0) (f := ind S) (g := up) (fun x _ ↦ start x))
    | succ r ih =>
      rw [sum_range_succ,Nat.cast_succ]
      linarith [ih (by omega),step r (by omega)]
  have top : avg (3*n : ℕ) up ≤ 1 := by
    have h := avg_mono (r := ((3*n : ℕ) : ℤ)) (f := up) (g := fun _ ↦ 1) (by
      intro x _; dsimp [up]; split <;> norm_num)
    have hs := size_pos (n := n) (r := 3*n) le_rfl
    change avg _ up ≤ size n _ / size n _ at h
    rwa [div_self hs.ne'] at h
  have expand (j : ℕ) : avg j (ind S) =
      ∑ x ∈ S, if rank x = j then (1:ℝ)/size n (rank x) else 0 := by
    unfold avg total
    rw [sum_div, ← sum_filter_add_sum_filter_not (univ : Finset (Cube n 3)) (· ∈ S)]
    have zero : (∑ x ∈ univ.filter (fun x ↦ x ∉ S),
        (if (rank x : ℤ) = j then ind S x else 0) / size n j) = 0 := by
      apply sum_eq_zero
      intro x hx
      simp [ind,(mem_filter.mp hx).2]
    rw [zero,add_zero,show univ.filter (· ∈ S) = S by ext x; simp]
    apply sum_congr rfl
    intro x hx
    by_cases hr : rank x = j <;> simp [hr,ind,hx]
  have h := (bound (3*n) le_rfl).trans top
  simp_rw [expand] at h
  rw [sum_comm] at h
  simpa [sum_ite_eq,show ∀ x : Cube n 3, rank x < 3*n+1 from
    fun x ↦ by have := rank_le x; omega] using h

def band {n : ℕ} (k c : ℕ) (B : Finset (Cube n 3)) :=
  B.filter (fun x ↦ c-k/2 ≤ rank x ∧ rank x ≤ c+(k+1)/2)

theorem band_antichain {n k c : ℕ} (hk : k/2 ≤ c) {B : Finset (Cube n 3)}
    (hB : KSeparated (B : Set (Cube n 3)) k) : antichain (band k c B) := by
  intro x hx y hy hxy
  obtain ⟨hxb,hxl,hxu⟩ := mem_filter.mp hx
  obtain ⟨hyb,hyl,hyu⟩ := mem_filter.mp hy
  by_contra hn
  have := hB hxb hyb hxy hn
  have := distance_le_rank_sub hxy
  omega

/-- A quantitative refinement of LYM using the gap below the peak rank size. -/
theorem antichain_loss {n : ℕ} (S : Finset (Cube n 3)) (hS : antichain S)
    (off : Cube n 3 → Prop) [DecidablePred off] {w g : ℝ} (hw : 0 < w) (hg : 0 ≤ g)
    (peak : ∀ x ∈ S, size n (rank x) ≤ w)
    (gap : ∀ x ∈ S, off x → size n (rank x)+g ≤ w) :
    S.card + g/w * (S.filter off).card ≤ w := by
  have point (x) (hx : x ∈ S) :
      1 + (if off x then g/w else 0) ≤ w * (1/size n (rank x)) := by
    have hpos := size_pos_of_word x
    have hpeak := peak x hx
    rw [mul_one_div]
    apply (le_div_iff₀ hpos).mpr
    split_ifs with h
    · have gg := gap x hx h
      have le : g/w * size n (rank x) ≤ g := by
        calc
          _ ≤ g/w*w := mul_le_mul_of_nonneg_left hpeak (div_nonneg hg hw.le)
          _ = g := div_mul_cancel₀ _ hw.ne'
      linarith only [gg,le]
    · simpa using hpeak
  have hs := sum_le_sum point
  have h := (lym S hS)
  rw [← mul_sum] at hs
  simpa [sum_add_distrib,sum_ite, mul_comm (g/w)] using hs.trans (mul_le_of_le_one_right hw.le h)

end
end WeightedChains.DThree.Diagonal
