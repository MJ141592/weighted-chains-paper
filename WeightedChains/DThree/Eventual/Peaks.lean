import WeightedChains.DThree.Eventual.Blocks
import WeightedChains.ResidueSymmetry

/-!
# The peak of the cyclic rank distribution

Reflection and the four-term digit recurrence give monotonicity around
the circle. Adding two digits preserves a strict gap at the middle.
-/

namespace WeightedChains.DThree.Eventual

open WeightedChains.Cube Finset

private def weight (k n : ℕ) (r : ℤ) : ℤ := (family n k (r : Phase k)).card

private theorem weight_sum (k n : ℕ) (r : ℤ) :
    weight k n r = ∑ x : Word n, if phase k x = (r : Phase k) then 1 else 0 := by
  simp [weight, family]

private theorem weight_step (k n : ℕ) (r : ℤ) :
    weight k (n+1) r = weight k n r + weight k n (r-1) + weight k n (r-2) + weight k n (r-3) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) ↦ Digit) 0
  rw [weight_sum, ← e.sum_comp, Fintype.sum_prod_type]
  have h (t : Digit) : (∑ y : Word n, if phase k (e (t,y)) = (r : Phase k) then (1:ℤ) else 0) =
      weight k n (r-t.val) := by
    rw [weight_sum]
    apply sum_congr rfl
    intro y _
    change (if phase k ((0 : Fin (n+1)).insertNth t y) = _ then _ else _) = _
    unfold phase
    rw [rank_insert, Nat.cast_add, Int.cast_sub, Int.cast_natCast, add_comm (t.val : Phase k)]
    simp only [← eq_sub_iff_add_eq]
  change (∑ t : Digit, ∑ y : Word n, if phase k (e (t,y)) = (r : Phase k) then (1:ℤ) else 0) = _
  simp only [h]
  rw [Fin.sum_univ_four]
  norm_num

/-- Adjoining a digit gives the four-term recurrence for residue counts. -/
theorem card_family_step (n k : ℕ) (r : Phase k) :
    (family (n+1) k r).card = (family n k r).card + (family n k (r-1)).card +
      (family n k (r-2)).card + (family n k (r-3)).card := by
  have h := weight_step k n (r.val : ℤ)
  simp only [weight,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_sub,Int.cast_one,
    Int.cast_ofNat] at h
  exact_mod_cast h

private theorem weight_period (k n : ℕ) (r : ℤ) :
    weight k n (r + (3*k+1 : ℕ)) = weight k n r := by
  unfold weight
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

private theorem weight_reflect (k n : ℕ) (r : ℤ) : weight k n (3*(n:ℤ)-r) = weight k n r := by
  rw [weight_sum, weight_sum, ← (reflectEquiv n 3).sum_comp
    (fun x ↦ if phase k x = ((3*(n:ℤ)-r : ℤ) : Phase k) then (1:ℤ) else 0)]
  apply sum_congr rfl
  intro x _
  change (if phase k (reflect x) = _ then _ else _) = _
  have he : phase k (reflect x) = (3*(n:Phase k)) - phase k x := by
    unfold phase
    rw [rank_reflect, Nat.cast_sub (rank_le x), Nat.cast_mul, Nat.cast_ofNat, mul_comm (n : Phase k) 3]
  rw [he]
  simp

private theorem weight_zero (k : ℕ) (r : ℤ) :
    weight k 0 r = if (r : Phase k) = 0 then 1 else 0 := by
  simp [weight_sum, phase, rank, eq_comm]

private theorem zero_small {k : ℕ} (hk : 2 ≤ k) (r : ℤ) (hl : -7 < r) (hu : r < 7) :
    weight k 0 r = if r = 0 then 1 else 0 := by
  have iff : (↑(3*k+1) : ℤ) ∣ r ↔ r = 0 :=
    ⟨fun h ↦ Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; push_cast; omega), fun h ↦ h ▸ dvd_zero _⟩
  simp only [weight_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, iff]

private theorem difference (k n : ℕ) (r : ℤ) :
    weight k (n+1) (r-1) - weight k (n+1) r = weight k n (r-4) - weight k n r := by
  simp only [weight_step]
  ring_nf

/-- A comparison of two integer rank indices whose midpoint lies on the upper semicircle. -/
private def Arc (f : ℤ → ℤ) (c M : ℤ) : Prop :=
  ∀ a b, a ≤ b → b-a ≤ M → c ≤ a+b → a+b ≤ c+M → f b ≤ f a

private theorem arc_of_adjacent {f : ℤ → ℤ} {c M : ℤ}
    (left : ∀ u, f (c-u) = f u) (right : ∀ u, f (c+M-u) = f u)
    (h : ∀ r, c+2 ≤ 2*r → 2*r ≤ c+M → f r ≤ f (r-1)) : Arc f c M := by
  intro a b hab hw hmin hmax
  let u := max a (c-a)
  let v := min b (c+M-b)
  have ha : f u = f a := by rcases max_choice a (c-a) with e|e <;> simp [u,e,left]
  have hb : f v = f b := by rcases min_choice b (c+M-b) with e|e <;> simp [v,e,right]
  have huv : u ≤ v := by dsimp [u,v]; omega
  have hcu : c ≤ 2*u := by dsimp [u]; omega
  have hvc : 2*v ≤ c+M := by dsimp [v]; omega
  rw [← ha, ← hb]
  obtain ⟨d,hd⟩ := Int.le.dest huv
  have step (j : ℕ) (hj : j ≤ d) : f (u+j) ≤ f u := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := h (u+(j+1:ℕ)) (by push_cast; omega) (by push_cast at *; omega)
      rw [show u+(j+1:ℕ)-1 = u+j by push_cast; omega] at e
      exact e.trans (ih (by omega))
  exact hd ▸ step d le_rfl

private theorem monotone_arc {k : ℕ} (_hk : 2 ≤ k) (n : ℕ) :
    Arc (weight k n) (3*(n:ℤ)) (3*k+1 : ℕ) := by
  apply arc_of_adjacent (weight_reflect k n) (fun u ↦ ?right)
  case right =>
    rw [show 3*(n:ℤ)+(3*k+1:ℕ)-u = (3*(n:ℤ)-u)+(3*k+1:ℕ) by ring, weight_period, weight_reflect]
  induction n with
  | zero =>
    intro r hmin hmax
    have hr : 0 < r := by omega
    have hlt : r < ↑(3*k+1) := by push_cast at *; omega
    have hn : ¬ (r : Phase k) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hd
      exact (not_lt_of_ge (Int.le_of_dvd hr hd)) hlt
    rw [weight_zero, if_neg hn]
    unfold weight
    positivity
  | succ n ih =>
    intro r hmin hmax
    have hr : Arc (weight k n) (3*(n:ℤ)) (3*k+1:ℕ) :=
      arc_of_adjacent (weight_reflect k n) (fun u ↦ by
        rw [show 3*(n:ℤ)+(3*k+1:ℕ)-u = (3*(n:ℤ)-u)+(3*k+1:ℕ) by ring, weight_period, weight_reflect]) ih
    have he := hr (r-4) r (by omega) (by push_cast; omega)
      (by push_cast at *; omega) (by push_cast at *; omega)
    linarith [difference k n r]

private theorem strict_middle {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hn : 2 ≤ n)
    (r : ℤ) (hr₁ : 2 ≤ 2*r-3*n) (hr₂ : 2*r-3*n ≤ 3) :
    weight k n r < weight k n (r-1) := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases h2 : n = 2
    · subst n
      have e : r = 4 := by omega
      subst r
      have hd := difference k 1 4
      norm_num [weight_step, zero_small hk] at hd ⊢
    by_cases h3 : n = 3
    · subst n
      have e : r = 6 := by omega
      subst r
      have hd := difference k 2 6
      norm_num [weight_step, zero_small hk] at hd ⊢
    obtain ⟨t, rfl⟩ : ∃ t, n = (t+1)+1 := ⟨n-2, by omega⟩
    let v := r-3
    have hv1 : 2 ≤ 2*v-3*t := by dsimp [v]; push_cast at *; omega
    have hv2 : 2*v-3*t ≤ 3 := by dsimp [v]; push_cast at *; omega
    have main := ih t (by omega) (by omega) v hv1 hv2
    have side (j : ℤ) (hj : 0 ≤ j) (hJ : j ≤ 3) : weight k t (v+j) ≤ weight k t (v-1-j) :=
      monotone_arc hk t _ _ (by omega) (by push_cast; omega) (by omega) (by push_cast; omega)
    have h1 := side 1 (by omega) (by omega)
    have h2' := side 2 (by omega) (by omega)
    have h3' := side 3 (by omega) (by omega)
    have hd := difference k (t+1) r
    rw [weight_step k t (r-4), weight_step k t r] at hd
    dsimp [v] at main h1 h2' h3'
    ring_nf at hd main h1 h2' h3' ⊢
    omega

theorem family_lower (n k : ℕ) :
    family n k (lowerMiddleRank n 3 : ℕ) = lowerResidueFinset n 3 k := by
  ext x
  rw [mem_family, mem_lowerResidueFinset_iff]
  exact ZMod.natCast_eq_natCast_iff ..

theorem family_upper (n k : ℕ) :
    family n k (upperMiddleRank n 3 : ℕ) = upperResidueFinset n 3 k := by
  ext x
  rw [mem_family, mem_upperResidueFinset_iff]
  exact ZMod.natCast_eq_natCast_iff ..

/-- The middle residue(s) are exactly the largest among all residues. -/
theorem largest_residue {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (r : Phase k) :
    (family n k r).card ≤ (lowerResidueFinset n 3 k).card ∧
      ((family n k r).card = (lowerResidueFinset n 3 k).card →
        family n k r = lowerResidueFinset n 3 k ∨ family n k r = upperResidueFinset n 3 k) := by
  let a : ℤ := lowerMiddleRank n 3
  let b : ℤ := upperMiddleRank n 3
  let c : ℤ := 3*(n:ℤ)
  let M : ℤ := (3*k+1 : ℕ)
  have hab : c-b = a := by dsimp [a,b,c,lowerMiddleRank,upperMiddleRank]; omega
  have hbmin : c ≤ 2*b := by dsimp [c,b,upperMiddleRank,lowerMiddleRank]; omega
  have hbmax : 2*b ≤ c+1 := by dsimp [c,b,upperMiddleRank,lowerMiddleRank]; omega
  have hM : 7 ≤ M := by dsimp [M]; omega
  have hlow : family n k (a : Phase k) = lowerResidueFinset n 3 k := by simpa [a] using family_lower n k
  have hupp : family n k (b : Phase k) = upperResidueFinset n 3 k := by simpa [b] using family_upper n k
  have hwb : weight k n b = (lowerResidueFinset n 3 k).card := by
    rw [← weight_reflect k n b]
    change weight k n (c-b) = _
    rw [hab,weight,hlow]
  let t := r-(b : Phase k)
  let v : ℤ := b+(t.val:ℤ)
  have hv : (v : Phase k) = r := by simp [v,t]
  have hvmin : b ≤ v := by dsimp [v]; omega
  have hvmax : v < b+M := by dsimp [v,M]; have := t.val_lt; omega
  let u := min v (c+M-v)
  have hub : b ≤ u := by dsimp [u]; omega
  have huc : 2*u ≤ c+M := by dsimp [u]; omega
  have hwu : weight k n u = (family n k r).card ∧ ((u : Phase k) = r ∨ ((c-u : ℤ) : Phase k) = r) := by
    rcases min_choice v (c+M-v) with ha | ha
    · change weight k n (min v (c+M-v)) = _ ∧ _
      rw [ha]
      exact ⟨by rw [weight,hv], Or.inl (show (u : Phase k) = r by rw [show u = v from ha,hv])⟩
    · have he : u = (c-v)+M := by change min v (c+M-v) = _; rw [ha]; ring
      rw [he]
      change weight k n ((3*(n:ℤ)-v)+(3*k+1:ℕ)) = _ ∧ _
      rw [weight_period, weight_reflect]
      refine ⟨by rw [weight,hv], Or.inr ?_⟩
      rw [show c-(c-v+M) = v-M by ring]
      simpa only [M, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero] using hv
  by_cases hmid : u = b
  · have he : (family n k r).card = (lowerResidueFinset n 3 k).card := by
      exact_mod_cast hwu.1.symm.trans ((congrArg (weight k n) hmid).trans hwb)
    refine ⟨he.le, fun _ ↦ ?_⟩
    rcases hwu.2 with h | h
    · rw [hmid] at h
      exact Or.inr (h ▸ hupp)
    · rw [hmid,hab] at h
      exact Or.inl (h ▸ hlow)
  · have hle := monotone_arc hk n (b+1) u (by omega) (by change u-(b+1) ≤ M; omega)
        (by change c ≤ b+1+u; omega) (by change b+1+u ≤ c+M; omega)
    have hlt := strict_middle hk n hn (b+1) (by change 2 ≤ 2*(b+1)-c; omega)
        (by change 2*(b+1)-c ≤ 3; omega)
    rw [show b+1-1 = b by ring] at hlt
    have hcard : (family n k r).card < (lowerResidueFinset n 3 k).card := by
      exact_mod_cast hwu.1 ▸ hwb ▸ (hle.trans_lt hlt)
    exact ⟨hcard.le,fun h ↦ (hcard.ne h).elim⟩

end WeightedChains.DThree.Eventual
