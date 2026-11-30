import WeightedChains.DThree.Truncated.Profile

/-! Local comparisons for a complete sequential path and for its product
with a Boolean cube of middle digits. -/

namespace WeightedChains.DThree.Truncated
open WeightedChains.Cube WeightedChains.LargeK WeightedChains.DThree.Eventual
open WeightedChains.DThree.Diagonal (rotate rotate_distance orbitSum marks)
open WeightedChains.SupportBands (truncated)
open Finset
noncomputable section

theorem rotate_rank {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Word n) :
    rank (rotate p x) = rank x := Equiv.sum_comp p (fun i ↦ (x i).val)

theorem compare_shape_to {n k R : ℕ} (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (cap : ∀ x ∈ B, rank x ≤ R)
    (A : Finset (Word n)) (invariant : ∀ p x, rotate p x ∈ A ↔ x ∈ A)
    {ι : Type*} (T : Finset ι) (v : ι → Word n)
    (compare : ∀ F : Finset (Word n), KSeparated (F : Set (Word n)) k →
      (∀ x ∈ F, rank x ≤ R) →
      (T.filter (fun i ↦ v i ∈ F)).card ≤ (T.filter (fun i ↦ v i ∈ A)).card) :
    score B (∑ i ∈ T, mon (v i)) ≤ score (A) (∑ i ∈ T, mon (v i)) := by
  classical
  simp_rw [map_sum,score_mon,orbitSum]
  rw [sum_comm, sum_comm (s := T)]
  apply sum_le_sum
  intro p _
  let F := univ.filter fun x : Word n ↦ rotate p x ∈ B
  have hsep : KSeparated (F : Set (Word n)) k := by
    intro x y hx hy hxy ne
    have h := sep (mem_filter.mp hx).2 (mem_filter.mp hy).2 (fun i ↦ hxy (p i))
      (fun eq ↦ ne ((rotate p).injective eq))
    rwa [rotate_distance] at h
  have hc (x) (hx : x ∈ F) : rank x ≤ R := by
    simpa only [rotate_rank] using cap (rotate p x) (mem_filter.mp hx).2
  have lhs (i) : marks B p (v i) = if v i ∈ F then 1 else 0 := by simp [marks,F]
  have rhs (i) : marks (A) p (v i) = if v i ∈ A then 1 else 0 := by
    simp [marks,invariant]
  simpa only [lhs,rhs,card_filter] using (show _ ≤ _ from compare F hsep hc)

theorem compare_shape {n k R : ℕ} (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (cap : ∀ x ∈ B, rank x ≤ R)
    {ι : Type*} (T : Finset ι) (v : ι → Word n)
    (compare : ∀ F : Finset (Word n), KSeparated (F : Set (Word n)) k →
      (∀ x ∈ F, rank x ≤ R) →
      (T.filter (fun i ↦ v i ∈ F)).card ≤ (T.filter (fun i ↦ v i ∈ truncated n 3 k R)).card) :
    score B (∑ i ∈ T, mon (v i)) ≤ score (truncated n 3 k R) (∑ i ∈ T, mon (v i)) := by
  apply compare_shape_to B sep cap _ _ T v compare
  intro p x
  simp [truncated,rotate_rank]

theorem rank_join {a b : ℕ} (u : Word a) (v : Word b) :
    rank (Fin.append u v) = rank u + rank v := (standard a b).rank_eq u v
theorem dist_join {a b : ℕ} (u u' : Word a) (v v' : Word b) :
    hammingDistance (Fin.append u v) (Fin.append u' v') = hammingDistance u u'+hammingDistance v v' :=
  (standard a b).dist_eq u v u' v'
theorem join_le {a b : ℕ} {u u' : Word a} {v v' : Word b} (h : u ≤ u') (g : v ≤ v') :
    Fin.append u v ≤ Fin.append u' v' := ((standard a b).le_iff _ _ _ _).mpr ⟨h,g⟩

theorem dist_bound {j : ℕ} (u v : Word j) : hammingDistance u v ≤ j := by
  simpa only [hammingDistance,Fintype.card_fin] using (card_le_univ (differingCoordinates u v))

theorem full_cell {k m R : ℕ} (B : Finset (Word (k+m))) (sep : KSeparated (B : Set (Word (k+m))) k)
    (cap : ∀ x ∈ B, rank x ≤ R) (z : Word m) :
    score B (pathPoly k*mon z) ≤ score (truncated (k+m) 3 k R) (pathPoly k*mon z) := by
  classical
  let v (i : ℕ) := Fin.append (seq k i) z
  have profile : (∑ i ∈ range (3*k+1), mon (v i)) = pathPoly k*mon z := by
    simp_rw [v,mon_append,← sum_mul,seq_profile]
  rw [← profile]
  apply compare_shape B sep cap
  intro F hF hc
  let I := (range (3*k+1)).filter fun i ↦ v i ∈ F
  let J := (range (3*k+1)).filter fun i ↦ v i ∈ truncated (k+m) 3 k R
  change I.card ≤ J.card
  have rankv {i} (hi : i < 3*k+1) : rank (v i) = i+rank z := by
    dsimp only [v]
    rw [rank_join,seq_rank _ _ (by omega)]
  have one : I.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨p0,pF⟩ := mem_filter.mp hp
    obtain ⟨q0,qF⟩ := mem_filter.mp hq
    have pr := rankv (mem_range.mp p0)
    have qr := rankv (mem_range.mp q0)
    have hd (u v' : ℕ) : hammingDistance (v u) (v v') ≤ k := by
      simp only [v,dist_join,Eventual.dist_self,add_zero]
      exact dist_bound _ _
    by_contra ne
    have diff : v p ≠ v q := fun e ↦ ne (by rw [e] at pr; omega)
    rcases le_total p q with l | l
    · exact (hd p q).not_gt (hF pF qF (join_le (seq_mono l) le_rfl) diff)
    · exact (hd q p).not_gt (hF qF pF (join_le (seq_mono l) le_rfl) (Ne.symm diff))
  by_cases non : I.Nonempty
  · obtain ⟨i,hi⟩ := non
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hi
    have bounds := hc (v i) h₁
    rw [rankv (mem_range.mp h₀)] at bounds
    let p := (R-rank z)%(3*k+1)
    have small : p < 3*k+1 := Nat.mod_lt _ (by omega)
    have hmod : p ≡ R-rank z [MOD 3*k+1] := by simp [p,Nat.ModEq]
    have eq : R-rank z +rank z = R := by omega
    have hp : p ∈ J := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr small,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [rankv small]
      refine ⟨by have := Nat.mod_le (R-rank z) (3*k+1); dsimp [p]; omega,?_⟩
      simpa only [eq,Nat.mul_comm k 3] using hmod.add_right (rank z)
    exact one.trans (card_pos.mpr ⟨p,hp⟩)
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]

theorem middle_le {s : ℕ} {u v : Cube s 1} (h : u ≤ v) : middleWord u ≤ middleWord v := by
  intro i
  change 1+(u i).val ≤ 1+(v i).val
  exact Nat.add_le_add_left (h i) _

theorem middle_dist {s : ℕ} {u v : Cube s 1} (h : u ≤ v) :
    hammingDistance (middleWord u) (middleWord v) ≤ rank v-rank u := by
  have dh := WeightedChains.DThree.distance_le_rank_sub (middle_le h)
  simpa only [middle_rank,Nat.add_sub_add_left] using dh

private def cell (j s t : ℕ) (v : ℕ × Cube s 1) : Word (j+(s+(t+t))) :=
  Fin.append (seq j v.1) (Fin.append (middleWord v.2) (paired t))

private theorem cell_profile (j s t : ℕ) :
    (∑ v ∈ (range (3*j+1)).product (univ : Finset (Cube s 1)), mon (cell j s t v)) =
      middle^s*pair^t*pathPoly j := by
  trans ∑ i ∈ range (3*j+1), ∑ u : Cube s 1, mon (cell j s t (i,u))
  · exact sum_product _ _ (fun v : ℕ × Cube s 1 ↦ mon (cell j s t v))
  simp only [cell,mon_append,paired_mon]
  simp_rw [← mul_sum,← sum_mul,middle_words,seq_profile]
  ring

private theorem on_hook {p Q i v i' v' : ℕ} (a : i ≤ p) (b : i' ≤ p)
    (same : min v (p-i) = min v' (p-i')) (order : i+v ≤ i'+v') (endRank : i'+v' ≤ Q) :
    i ≤ i' ∧ v ≤ v' ∧ v'-v ≤ Q-p := by omega

/-- Different selected points of a truncated rectangle belong to different
symmetric hooks. Each occupied hook supplies a distinct cell of rank R. -/
theorem short_cell {j s t k R : ℕ} (B : Finset (Word (j+(s+(t+t)))))
    (sep : KSeparated (B : Set (Word (j+(s+(t+t))))) k) (cap : ∀ x ∈ B, rank x ≤ R)
    (width : j < k) (nontrivial : j+(s+(t+t)) = 0 ∨ 0 < t+j)
    (cut : R ≤ j+(s+(t+t))+k+1) (mid : 2*R ≤ 3*(j+(s+(t+t)))) :
    score B (middle^s*pair^t*pathPoly j) ≤ score (truncated (j+(s+(t+t))) 3 k R)
      (middle^s*pair^t*pathPoly j) := by
  classical
  rw [← cell_profile]
  apply compare_shape B sep cap
  intro F hF hc
  let T := (range (3*j+1)).product (univ : Finset (Cube s 1))
  let E := cubeSCD s 1
  let label (x : ℕ × Cube s 1) := (E.encode x.2).1
  let pos (x : ℕ × Cube s 1) : ℕ := (E.encode x.2).2.val
  let hook (x : ℕ × Cube s 1) := min (pos x) (3*j-x.1)
  let I := T.filter fun v ↦ cell j s t v ∈ F
  let J := T.filter fun v ↦ cell j s t v ∈ truncated (j+(s+(t+t))) 3 k R
  change I.card ≤ J.card
  have rankv (x : ℕ × Cube s 1) (hx : x ∈ T) :
      rank (cell j s t x) = 3*t+s+E.startRank (label x)+x.1+pos x := by
    have h := mem_range.mp (mem_product.mp hx).1
    have a := E.rank_encode x.2
    simp only [cell,rank_join,seq_rank _ _ (by omega : x.1 ≤ 3*j),middle_rank,paired_rank]
    dsimp [label,pos]
    omega
  have build (x : I) : ∃ y ∈ J, label y = label x.val ∧ hook y = hook x.val := by
    obtain ⟨xt,xf⟩ := mem_filter.mp x.property
    have a := mem_range.mp (mem_product.mp xt).1
    have c := hc _ xf
    rw [rankv _ xt] at c
    let b := E.startRank (label x.val)
    let ell := E.steps (label x.val)
    let h := hook x.val
    let Q := R-(3*t+s+b)
    have ch : 2*b+ell = s := by simpa [b,ell] using E.symmetric (label x.val)
    have pv : pos x.val ≤ ell := Nat.le_of_lt_succ (E.encode x.val.2).2.isLt
    have hh : h ≤ 3*j-x.val.1 ∧ h ≤ pos x.val := ⟨min_le_right ..,min_le_left ..⟩
    have cb : 3*t+s+b+h ≤ R := by dsimp [b] at *; omega
    have budget := CappedTails.hook_budget (n := j+(s+(t+t))) (ell := ell) (i := h)
      (by omega) ch width nontrivial cut mid cb
    let i := min Q (3*j)-h
    let u := Q-i
    have il : i ≤ 3*j := by dsimp [i]; omega
    have ul : u ≤ ell := by dsimp [i,u,Q]; omega
    let v := E.encode.symm ⟨label x.val,⟨u,by omega⟩⟩
    let y : ℕ × Cube s 1 := (i,v)
    have yt : y ∈ T := mem_product.mpr ⟨mem_range.mpr (by change i < _; omega),mem_univ _⟩
    have e₁ : label y = label x.val := by simp [label,y,v]
    have e₂ : pos y = u := congrArg (fun w : Σ a, Fin (E.steps a+1) ↦ w.2.val)
      (E.encode.apply_symm_apply ⟨label x.val,⟨u,by omega⟩⟩)
    have e₃ : hook y = h := by dsimp only [hook]; rw [e₂]; change min u (3*j-i) = h; dsimp [i,u,Q]; omega
    refine ⟨y,mem_filter.mpr ⟨yt,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,e₁,e₃⟩
    have ry := rankv y yt
    rw [e₁,e₂] at ry
    change rank (cell j s t y) = 3*t+s+b+i+u at ry
    have hit : rank (cell j s t y) = R := by dsimp [i,u,Q] at ry; omega
    rw [hit]
    exact ⟨le_rfl,Nat.ModEq.refl _⟩
  choose f hf hl hh using build
  have ordered (x y : I) (el : label x.val = label y.val) (eh : hook x.val = hook y.val)
      (ord : x.val.1+pos x.val ≤ y.val.1+pos y.val) : x = y := by
    obtain ⟨xt,xf⟩ := mem_filter.mp x.property
    obtain ⟨yt,yf⟩ := mem_filter.mp y.property
    have ax := mem_range.mp (mem_product.mp xt).1
    have ay := mem_range.mp (mem_product.mp yt).1
    have capy := hc _ yf
    rw [rankv _ yt, ← el] at capy
    let b := E.startRank (label x.val)
    have ch : 2*b + E.steps (label x.val) = s := by simpa [b] using E.symmetric (label x.val)
    have hq := on_hook (Q := R-(3*t+s+b)) (by omega : x.val.1 ≤ 3*j) (by omega : y.val.1 ≤ 3*j)
      eh ord (by dsimp [b]; omega)
    have hbudget := CappedTails.hook_budget (n := j+(s+(t+t))) (i := 0)
      (by omega) ch width nontrivial cut mid (by dsimp [b]; omega)
    have uv : x.val.2 ≤ y.val.2 := by
      rcases E.comparable_of_same_chain el with h | h
      · exact h
      · by_contra ne
        have lt := rank_strictMono h (fun e ↦ ne e.ge)
        rw [E.rank_encode y.val.2,E.rank_encode x.val.2] at lt
        change E.startRank (label y.val)+pos y.val < E.startRank (label x.val)+pos x.val at lt
        rw [← el] at lt
        omega
    have le : cell j s t x.val ≤ cell j s t y.val := join_le (seq_mono hq.1) (join_le (middle_le uv) le_rfl)
    have near : hammingDistance (cell j s t x.val) (cell j s t y.val) ≤ k := by
      simp only [cell,dist_join,Eventual.dist_self,add_zero]
      have a := dist_bound (seq j x.val.1) (seq j y.val.1)
      have m := middle_dist uv
      have lx := E.rank_encode x.val.2
      have ly := E.rank_encode y.val.2
      change rank x.val.2 = b+pos x.val at lx
      change rank y.val.2 = E.startRank (label y.val)+pos y.val at ly
      rw [← el] at ly
      change rank y.val.2 = b+pos y.val at ly
      omega
    have e : cell j s t x.val = cell j s t y.val := by
      by_contra ne
      exact near.not_gt (hF xf yf le ne)
    have er := congrArg rank e
    rw [rankv _ xt,rankv _ yt,← el] at er
    have ep : x.val.1 = y.val.1 := by omega
    have eqp : pos x.val = pos y.val := by omega
    apply Subtype.ext
    apply Prod.ext ep
    apply E.encode.injective
    apply Sigma.ext el
    exact (Fin.heq_ext_iff (congrArg (fun a ↦ E.steps a+1) el)).mpr eqp
  have inj : Function.Injective f := by
    intro x y eq
    have el : label x.val = label y.val := by rw [← hl x,eq,hl]
    have eh : hook x.val = hook y.val := by rw [← hh x,eq,hh]
    rcases le_total (x.val.1+pos x.val) (y.val.1+pos y.val) with ord | ord
    · exact ordered x y el eh ord
    · exact (ordered y x el.symm eh.symm ord).symm
  let g : I ↪ (ℕ × Cube s 1) := ⟨f,inj⟩
  have sub : univ.map g ⊆ J := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact hf i
  simpa using card_le_card sub

end
end WeightedChains.DThree.Truncated
