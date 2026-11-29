import WeightedChains.DThree.Diagonal.FiveData
import WeightedChains.DThree.Diagonal.Rigidity
import WeightedChains.DThree.Diagonal.OrbitAverage

/-! The complete cardinality and equality assertions in the smallest open dimension. -/

namespace WeightedChains.DThree.Diagonal.Five

open WeightedChains.Cube Finset FiniteCover

def encode : Word 5 ≃ Code := finFunctionFinEquiv

private theorem eq_digit (u : Code) (i : Fin 5) : (encode.symm u i).val = digit u i.val := rfl

private theorem eq_rank (v : Code) : rank (encode.symm v) = level v := by
  simp [rank,Fin.sum_univ_succ,level,eq_digit,Nat.add_assoc]

private theorem eq_dist (u v : Code) : hammingDistance (encode.symm u) (encode.symm v) = distance u v := by
  simp [hammingDistance,differingCoordinates,card_filter,Fin.sum_univ_succ,distance,sepCost,
    Fin.ext_iff,eq_digit,Nat.add_assoc]

private theorem below_true (u v : Code) : below u v = true ↔ encode.symm u ≤ encode.symm v := by
  simp only [below,Bool.and_eq_true,Nat.ble_eq]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩

private theorem row_bound (B : Finset (Word 5)) (hB : KSeparated (B : Set (Word 5)) 2)
    (S : Finset Code) (hs : ∀ v, v ∈ S ↔ encode.symm v ∈ B) (vs : List Code) (hv : valid vs) :
    (vs.filter fun v ↦ v ∈ S).length ≤ 1 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv' : vs.all (conflicts v) = true ∧ valid vs = true := by
      simpa only [valid,Bool.and_eq_true] using hv
    obtain ⟨ha,hb⟩ := hv'
    by_cases h : v ∈ S
    · have miss (z) (hz : z ∈ vs) : z ∉ S := by
        have hc := List.all_eq_true.mp ha z hz
        have hc' : (below v z = true ∧ v ≠ z) ∧ distance v z ≤ 2 := by
          simpa [conflicts] using hc
        obtain ⟨⟨hle,hn⟩,hd⟩ := hc'
        intro hm
        have hfar := hB ((hs v).mp h) ((hs z).mp hm) ((below_true v z).mp hle)
          (fun he ↦ hn (encode.symm.injective he))
        rw [eq_dist] at hfar
        exact hfar.not_ge hd
      have he : (vs.filter (fun z ↦ z ∈ S)).isEmpty := by
        rw [List.isEmpty_iff,List.filter_eq_nil_iff]
        simpa using miss
      simp [h,List.isEmpty_iff.mp he]
    · simpa [h] using ih hb

private theorem in_middle {u v : Code} (hu : level u = 7) (hv : level v = 8)
    (hle : encode.symm u ≤ encode.symm v) : (⟨8712,[u,v]⟩ : Row 1024) ∈ rows := by
  apply List.mem_append_right _
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_map.mpr ⟨u,?_,rfl⟩,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
  · simp [layer,hu,List.mem_finRange]
  · simp [layer,hv,List.mem_finRange,(below_true u v).mpr hle]

set_option maxRecDepth 8192 in
private theorem counted_lower :
    (List.finRange 1024).countP (fun v ↦ level v % 7 == 0) = 161 := by rfl

private theorem lower_size : (lowerResidueFinset 5 3 2).card = 161 := by
  let A := lowerResidueFinset 5 3 2
  have he : A.map encode.toEmbedding = univ.filter (fun v : Code ↦ level v % 7 = 0) := by
    ext v
    simp only [mem_map_equiv,mem_filter,mem_univ,true_and]
    change encode.symm v ∈ lowerResidueFinset 5 3 2 ↔ _
    simp only [lowerResidueFinset,mem_filter,mem_univ,true_and]
    change (rank (encode.symm v) ≡ 7 [MOD 7]) ↔ _
    rw [eq_rank]
    rfl
  calc
    A.card = (A.map encode.toEmbedding).card := (card_map _).symm
    _ = _ := by
      rw [he,← List.toFinset_finRange,List.Nodup.card_eq_countP (List.nodup_finRange _)]
      exact counted_lower

private theorem count_eq (v : Code) (j : Fin 4) : countDigit v j.val = typeOf (encode.symm v) j := by
  rw [typeOf,card_filter]
  simp only [countDigit,Fin.ext_iff,Fin.sum_univ_succ,eq_digit,Fin.val_zero,Fin.val_succ,
    Fin.sum_univ_zero,Nat.zero_add,Nat.add_zero,Nat.add_assoc]

private theorem same_counts {u v : Code} (h : key u = key v) :
    ∀ j, typeOf (encode.symm u) j = typeOf (encode.symm v) j := by
  have small (x : Code) (j : Fin 4) : countDigit x j.val ≤ 5 := by
    rw [count_eq]; exact (card_filter_le ..).trans_eq (by simp)
  have bound (x) : countDigit x 0 + 6*countDigit x 1 + 36*countDigit x 2 < 216 := by
    have h0 := small x 0; have h1 := small x 1; have h2 := small x 2
    change countDigit x 0 ≤ 5 at h0; change countDigit x 1 ≤ 5 at h1; change countDigit x 2 ≤ 5 at h2
    omega
  have hh := congrArg Fin.val h
  change (countDigit u 0 + 6*countDigit u 1 + 36*countDigit u 2) % 216 =
    (countDigit v 0 + 6*countDigit v 1 + 36*countDigit v 2) % 216 at hh
  rw [Nat.mod_eq_of_lt (bound u),Nat.mod_eq_of_lt (bound v)] at hh
  simp_rw [← count_eq]
  have sum (x : Code) : countDigit x 0 + countDigit x 1 + countDigit x 2 + countDigit x 3 = 5 := by
    have hs := sum_typeOf (encode.symm x)
    change (∑ j : Fin 4, typeOf (encode.symm x) j) = 5 at hs
    rw [Fin.sum_univ_four] at hs
    simpa only [← count_eq,Fin.coe_ofNat_eq_mod,Nat.reduceMod] using hs
  have hsmall (x : Code) : countDigit x 0 ≤ 5 ∧ countDigit x 1 ≤ 5 := ⟨small x 0,small x 1⟩
  obtain ⟨hu0,hu1⟩ := hsmall u
  obtain ⟨hv0,hv1⟩ := hsmall v
  have su := sum u; have sv := sum v
  intro j
  fin_cases j
  · change countDigit u 0 = countDigit v 0; omega
  · change countDigit u 1 = countDigit v 1; omega
  · change countDigit u 2 = countDigit v 2; omega
  · change countDigit u 3 = countDigit v 3; omega

noncomputable section

private def value (B : Finset (Word 5)) (i : Fin 216) : ℕ := by
  classical
  exact if h : ∃ v : Code, key v=i then orbitSum B (encode.symm h.choose) else 0

private theorem value_key (B : Finset (Word 5)) (v : Code) :
    value B (key v) = orbitSum B (encode.symm v) := by
  classical
  have h : ∃ u : Code, key u=key v := ⟨v,rfl⟩
  rw [value,dif_pos h]
  exact orbitSum_same_type B (same_counts h.choose_spec)

private def countRow (B : Finset (Word 5)) (p : Perm 5) (vs : List Code) :=
  (vs.map (fun v ↦ marks B p (encode.symm v))).sum

private theorem compare_row (B : Finset (Word 5)) (hB : KSeparated (B : Set (Word 5)) 2)
    (p : Perm 5) (vs : List Code) (h : valid vs) : countRow B p vs ≤ 1 := by
  classical
  let C : Finset (Word 5) := univ.filter (fun x ↦ rotate p x ∈ B)
  have sep : KSeparated (C : Set (Word 5)) 2 := by
    intro x y hx hy hxy hne
    rw [← rotate_distance p]
    exact hB (mem_filter.mp hx).2 (mem_filter.mp hy).2 (fun t ↦ hxy (p t))
      (fun he ↦ hne ((rotate p).injective he))
  let S := C.map encode.toEmbedding
  have hs (v : Code) : v ∈ S ↔ encode.symm v ∈ C := by simp [S]
  have mark (v : Code) : marks B p (encode.symm v) = if v ∈ S then 1 else 0 := by
    simp [marks,hs,C]
  have length (l : List Code) : countRow B p l = (l.filter (fun v ↦ v ∈ S)).length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      change marks _ _ _ + countRow B p l = _
      rw [ih,mark]
      by_cases hx : x ∈ S <;> simp [hx,Nat.add_comm]
  rw [length]
  exact row_bound C sep S hs vs h

private theorem row_sum (B : Finset (Word 5)) (vs : List Code) :
    ((vs.map key).map (value B)).sum = ∑ p : Perm 5, countRow B p vs := by
  induction vs with
  | nil => simp [countRow]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,value_key,ih]
    change orbitSum B (encode.symm x) + _ = ∑ p, (marks B p (encode.symm x) + countRow B p xs)
    rw [sum_add_distrib,orbitSum]

private theorem population_mass (B : Finset (Word 5)) :
    ∑ i : Fin 216, population[i.val]*value B i = Fintype.card (Perm 5)*B.card := by
  calc
    _ = ∑ v : Code, value B (key v) := population_sum key (value B)
    _ = ∑ v : Code, orbitSum B (encode.symm v) := sum_congr rfl (fun v _ ↦ value_key B v)
    _ = _ := (Equiv.sum_comp encode.symm (orbitSum B)).trans (sum_orbit B)

private theorem scores_mass (B : Finset (Word 5)) :
    (∑ i : Fin 216, scores[i.val]*value B i) = mass typeRows (value B) :=
  tally_zero_sum (value B) typeRows

private theorem no_missed_of_hits {n c : ℕ} (B : Finset (Word n))
    (hits : ∀ x y : Word n, rank x = c → rank y = c+1 → x ≤ y → x ∉ B → y ∉ B → False) :
    missed c B = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ hh
  obtain ⟨hx,hy,hxy,hxb,hyb⟩ := mem_missed.mp hh
  exact hits x y hx hy hxy hxb hyb

set_option maxRecDepth 8192 in
attribute [local irreducible] key rows typeRows population scores in
theorem cardinality_and_uniqueness_of_cover
    (cost_eq : cost typeRows = 491040*161)
    (covers : ∀ j : Fin 216, 491040*population[j.val] ≤ scores[j.val])
    (valid_rows : ∀ r ∈ rows, valid r.vertices = true) (B : Finset (Word 5))
    (hB : KSeparated (B : Set (Word 5)) 2) :
    B.card ≤ 161 ∧ (B.card = 161 ↔ B = lowerResidueFinset 5 3 2 ∨ B = upperResidueFinset 5 3 2) := by
  let U := Fintype.card (Perm 5)
  have hU : 0 < U := Fintype.card_pos
  have each (r : Row 216) (hr : r ∈ typeRows) : (r.vertices.map (value B)).sum ≤ U := by
    rw [typeRows] at hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    rw [row_sum]
    simpa [U] using sum_le_sum (s := univ) (fun p _ ↦ compare_row B hB p s.vertices (valid_rows s hs))
  have l := sum_le_sum (s := univ) (fun i _ ↦ Nat.mul_le_mul_right (value B i) (covers i))
  simp_rw [Nat.mul_assoc] at l
  rw [← mul_sum,population_mass,scores_mass] at l
  have upper := mass_le typeRows (value B) each
  have hc : B.card ≤ 161 := by
    have hh := l.trans upper
    rw [cost_eq] at hh
    change 491040*(U*B.card) ≤ 491040*161*U at hh
    rw [Nat.mul_assoc 491040 161 U,Nat.mul_comm 161 U] at hh
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hh (by norm_num)) hU
  refine ⟨hc,?_,?_⟩
  · intro he
    have sat : mass typeRows (value B) = cost typeRows*U := by
      apply le_antisymm upper
      rw [cost_eq]
      rw [he] at l
      simpa [U,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using l
    have noEdges : missed 7 B = ∅ := by
      apply no_missed_of_hits
      intro x y hx hy hxy hxb hyb
      let u := encode x
      let v := encode y
      have hu : encode.symm u = x := encode.symm_apply_apply _
      have hv : encode.symm v = y := encode.symm_apply_apply _
      have hr := in_middle (u := u) (v := v) (by rw [← eq_rank,hu,hx])
        (by rw [← eq_rank,hv,hy]) (by rwa [hu,hv])
      let t : Row 1024 := ⟨8712,[u,v]⟩
      have member : (⟨t.weight,t.vertices.map key⟩ : Row 216) ∈ typeRows :=
        by rw [typeRows]; exact List.mem_map.mpr ⟨t,hr,rfl⟩
      have hsum := attained typeRows (value B) each sat member (by norm_num [t])
      change ((t.vertices.map key).map (value B)).sum = U at hsum
      rw [row_sum] at hsum
      have lt : ∑ p : Perm 5, countRow B p t.vertices < ∑ _p : Perm 5, 1 := by
        apply sum_lt_sum (fun p _ ↦ compare_row B hB p t.vertices (valid_rows t hr))
        refine ⟨1,mem_univ _,?_⟩
        change marks B 1 (encode.symm u) + (marks B 1 (encode.symm v) + 0) < 1
        rw [hu,hv]
        simp [marks,rotate,hxb,hyb]
      simp [hsum,U] at lt
    exact (of_no_missed (by norm_num : 5 = 2*2+1) (by norm_num) B hB noEdges).2.mp (he.trans lower_size.symm)
  · rintro (rfl|rfl)
    · exact lower_size
    · exact (card_lowerResidueFinset_eq_card_upperResidueFinset 5 3 2).symm.trans lower_size

end
end WeightedChains.DThree.Diagonal.Five
