import Mathlib

/-! A finite permutation with large short inversions also obeys the cyclic
restriction at its end. -/
namespace WeightedChains.DThree.SectionBoundary

private def boundary (m a b c d e f : ℕ) : Prop :=
  (1 ≤ d → d = a+1 ∨ d = b+1 ∨ d = c+1) ∧
  (2 ≤ d → d = a+2 ∨ d = b+2 ∨ d = c+2) ∧
  (3 ≤ d → d = a+3 ∨ d = b+3 ∨ d = c+3) ∧
  (1 ≤ e → e = b+1 ∨ e = c+1 ∨ e = d+1) ∧
  (2 ≤ e → e = b+2 ∨ e = c+2 ∨ e = d+2) ∧
  (3 ≤ e → e = b+3 ∨ e = c+3 ∨ e = d+3) ∧
  (1 ≤ f → f = c+1 ∨ f = d+1 ∨ f = e+1) ∧
  (2 ≤ f → f = c+2 ∨ f = d+2 ∨ f = e+2) ∧
  (3 ≤ f → f = c+3 ∨ f = d+3 ∨ f = e+3) ∧
  (a+1 < m → b = a+1 ∨ c = a+1 ∨ d = a+1) ∧
  (a+2 < m → b = a+2 ∨ c = a+2 ∨ d = a+2) ∧
  (a+3 < m → b = a+3 ∨ c = a+3 ∨ d = a+3) ∧
  (b+1 < m → c = b+1 ∨ d = b+1 ∨ e = b+1) ∧
  (b+2 < m → c = b+2 ∨ d = b+2 ∨ e = b+2) ∧
  (b+3 < m → c = b+3 ∨ d = b+3 ∨ e = b+3) ∧
  (c+1 < m → d = c+1 ∨ e = c+1 ∨ f = c+1) ∧
  (c+2 < m → d = c+2 ∨ e = c+2 ∨ f = c+2) ∧
  (c+3 < m → d = c+3 ∨ e = c+3 ∨ f = c+3) ∧
  (a < b ∨ b+(m-3) ≤ a) ∧
  (a < c ∨ c+(m-3) ≤ a) ∧
  (b < c ∨ c+(m-3) ≤ b) ∧
  (d < e ∨ e+(m-3) ≤ d) ∧
  (d < f ∨ f+(m-3) ≤ d) ∧
  (e < f ∨ f+(m-3) ≤ e)
set_option maxHeartbeats 8000000 in
private theorem corner (m a b c d e f : ℕ) (hm : 7 ≤ m) (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) (he : e < m) (hf : f < m)
    (h : boundary m a b c d e f) :
  (a < d ∨ d+(m-3) ≤ a) ∧ (b < d ∨ d+(m-3) ≤ b) ∧ (b < e ∨ e+(m-3) ≤ b) ∧ (c < d ∨ d+(m-3) ≤ c) ∧ (c < e ∨ e+(m-3) ≤ c) ∧ (c < f ∨ f+(m-3) ≤ c) :=  by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- In a permutation and its inverse, suppose an inversion involving two
indices at distance at most three jumps across all but three values. Then
the same assertion holds for index intervals wrapping around the endpoint.
The only new pairs have one of the final three indices and one of the first
three indices. -/
theorem wrap_of_short_inversions {m : ℕ} (hm : 7 ≤ m) (q : ℕ → ℕ)
    (bounded : ∀ i < m, q i < m)
    (one : ∀ i < m, ∀ j < m, q i = q j → i=j)
    (onto : ∀ t < m, ∃ i < m, q i=t)
    (forward : ∀ i j, i < j → j < m → j ≤ i+3 → q j < q i → q j+(m-3) ≤ q i)
    (back : ∀ i j, i < j → j < m → q i ≤ q j+3 → q j < q i → i+(m-3) ≤ j)
    {i j : ℕ} (ij : j < i) (im : i < m) (gap : m+j ≤ i+3) (drop : q j < q i) :
    q j+(m-3) ≤ q i := by
  have pred (v d : ℕ) (vm : v < m) (pos : 1 ≤ d) (small : d ≤ 3) (live : d ≤ q v) :
      ∃ u < m, q v=q u+d ∧ (u < v ∨ v+(m-3) ≤ u) := by
    obtain ⟨u,um,hu⟩ := onto (q v-d) (by have := bounded v vm; omega)
    refine ⟨u,um,by omega,?_⟩
    by_cases le : u < v
    · exact Or.inl le
    · have ne : u ≠ v := by intro eq; subst u; omega
      exact Or.inr (back v u (by omega) um (by omega) (by omega))
  have succ (v d : ℕ) (vm : v < m) (pos : 1 ≤ d) (small : d ≤ 3) (live : q v+d < m) :
      ∃ u < m, q u=q v+d ∧ (v < u ∨ u+(m-3) ≤ v) := by
    obtain ⟨u,um,hu⟩ := onto (q v+d) live
    refine ⟨u,um,hu,?_⟩
    by_cases le : v < u
    · exact Or.inl le
    · have ne : u ≠ v := by intro eq; subst u; omega
      exact Or.inr (back u v (by omega) vm (by omega) (by omega))
  have pair {v u : ℕ} (vu : v < u) (um : u < m) (small : u ≤ v+3) :
      q v < q u ∨ q u+(m-3) ≤ q v := by
    by_cases h : q v < q u
    · exact Or.inl h
    · have ne : q v ≠ q u := fun e ↦ vu.ne (one v (by omega) u um e)
      exact Or.inr (forward v u vu um small (by omega))
  have pr0 (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3) (valid : t ≤ q 0) :
      q 0=q (m-3)+t ∨ q 0=q (m-2)+t ∨ q 0=q (m-1)+t := by
    obtain ⟨w,hw,eq,loc⟩ := pred 0 t (by omega) ht ht' valid
    have choices : w=(m-3) ∨ w=(m-2) ∨ w=(m-1) := by omega
    rcases choices with h|h|h <;> rw [h] at eq <;> tauto
  have pr1 (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3) (valid : t ≤ q 1) :
      q 1=q (m-2)+t ∨ q 1=q (m-1)+t ∨ q 1=q 0+t := by
    obtain ⟨w,hw,eq,loc⟩ := pred 1 t (by omega) ht ht' valid
    have choices : w=(m-2) ∨ w=(m-1) ∨ w=0 := by omega
    rcases choices with h|h|h <;> rw [h] at eq <;> tauto
  have pr2 (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3) (valid : t ≤ q 2) :
      q 2=q (m-1)+t ∨ q 2=q 0+t ∨ q 2=q 1+t := by
    obtain ⟨w,hw,eq,loc⟩ := pred 2 t (by omega) ht ht' valid
    have choices : w=(m-1) ∨ w=0 ∨ w=1 := by omega
    rcases choices with h|h|h <;> rw [h] at eq <;> tauto
  have sc0 (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3) (valid : q (m-3)+t < m) :
      q (m-2)=q (m-3)+t ∨ q (m-1)=q (m-3)+t ∨ q 0=q (m-3)+t := by
    obtain ⟨w,hw,eq,loc⟩ := succ (m-3) t (by omega) ht ht' valid
    have choices : w=(m-2) ∨ w=(m-1) ∨ w=0 := by omega
    rcases choices with h|h|h <;> rw [h] at eq <;> tauto
  have sc1 (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3) (valid : q (m-2)+t < m) :
      q (m-1)=q (m-2)+t ∨ q 0=q (m-2)+t ∨ q 1=q (m-2)+t := by
    obtain ⟨w,hw,eq,loc⟩ := succ (m-2) t (by omega) ht ht' valid
    have choices : w=(m-1) ∨ w=0 ∨ w=1 := by omega
    rcases choices with h|h|h <;> rw [h] at eq <;> tauto
  have sc2 (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3) (valid : q (m-1)+t < m) :
      q 0=q (m-1)+t ∨ q 1=q (m-1)+t ∨ q 2=q (m-1)+t := by
    obtain ⟨w,hw,eq,loc⟩ := succ (m-1) t (by omega) ht ht' valid
    have choices : w=0 ∨ w=1 ∨ w=2 := by omega
    rcases choices with h|h|h <;> rw [h] at eq <;> tauto
  have bd : boundary m (q (m-3)) (q (m-2)) (q (m-1)) (q 0) (q 1) (q 2) := by
    exact ⟨pr0 1 (by omega) (by omega),
      pr0 2 (by omega) (by omega),
      pr0 3 (by omega) (by omega),
      pr1 1 (by omega) (by omega),
      pr1 2 (by omega) (by omega),
      pr1 3 (by omega) (by omega),
      pr2 1 (by omega) (by omega),
      pr2 2 (by omega) (by omega),
      pr2 3 (by omega) (by omega),
      sc0 1 (by omega) (by omega),
      sc0 2 (by omega) (by omega),
      sc0 3 (by omega) (by omega),
      sc1 1 (by omega) (by omega),
      sc1 2 (by omega) (by omega),
      sc1 3 (by omega) (by omega),
      sc2 1 (by omega) (by omega),
      sc2 2 (by omega) (by omega),
      sc2 3 (by omega) (by omega),
      pair (by omega) (by omega) (by omega),
      pair (by omega) (by omega) (by omega),
      pair (by omega) (by omega) (by omega),
      pair (by omega) (by omega) (by omega),
      pair (by omega) (by omega) (by omega),
      pair (by omega) (by omega) (by omega)⟩
  obtain ⟨h03,h13,h14,h23,h24,h25⟩ := corner m (q (m-3)) (q (m-2)) (q (m-1)) (q 0) (q 1) (q 2) hm
    (bounded (m-3) (by omega)) (bounded (m-2) (by omega)) (bounded (m-1) (by omega)) (bounded 0 (by omega)) (bounded 1 (by omega)) (bounded 2 (by omega)) bd
  have hi : i=m-3 ∨ i=m-2 ∨ i=m-1 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> omega

end WeightedChains.DThree.SectionBoundary
