import WeightedChains.DThree.Eventual.Residues
import WeightedChains.DThree.Eventual.Peaks

/-! Rigidity of rank residues prescribed independently in coordinate sections. -/
namespace WeightedChains.DThree.SectionPhases

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section

variable {a b k : ℕ}

/-- The words missing from the prescribed suffix residue in one section. -/
def holes (B : Finset (Word (a+b))) (f : Word a → Phase k) (x : Word a) : Finset (Word b) :=
  (family b k (f x)).filter fun y ↦ (standard a b).equiv (x,y) ∉ B

theorem zero_rank (m : ℕ) : rank (⊥ : Word m) = 0 :=
  sum_eq_zero (fun _ _ ↦ rfl)

theorem rank_realized {m t : ℕ} (h : t ≤ 3*m) : ∃ w : Word m, rank w = t := by
  have top_rank : rank (⊤ : Word m) = m*3 := by simp [rank, Pi.top_apply]
  obtain ⟨w, _, _, hw⟩ := DThree.exists_at_offset (bot_le : (⊥ : Word m) ≤ ⊤) t (by
    rw [zero_rank,top_rank]; omega)
  exact ⟨w, by simpa only [zero_rank,zero_add] using hw⟩

private theorem phase_realized (s : Phase k) : ∃ w : Word k, phase k w = s := by
  obtain ⟨T,ht,_⟩ := test_through (⊥ : Word k)
  obtain ⟨w,_,hw⟩ := ht.phase_exists s
  exact ⟨w,hw⟩

theorem phase_pair {p q : ℕ} (u : Word p) (v : Word q) :
    phase k ((standard p q).equiv (u,v)) = phase k u + phase k v := by
  simp only [phase, Blocks.rank_eq, Nat.cast_add]

theorem dist_le (u v : Word b) : hammingDistance u v ≤ b := by
  simpa only [hammingDistance,card_univ,Fintype.card_fin] using
    (card_le_univ (differingCoordinates u v))

/-- Pairwise disjoint potential conflicts force that many missing words. -/
private theorem count_holes {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (l r : α ↪ β) (L R : Finset β) (h : ∀ z, l z ∈ L ∨ r z ∈ R) :
    Fintype.card α ≤ L.card + R.card := by
  classical
  let S := univ.filter fun z ↦ l z ∈ L
  have left : S.map l ⊆ L := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact (mem_filter.mp hz).2
  have right : Sᶜ.map r ⊆ R := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact (h z).resolve_left fun hL ↦ (mem_compl.mp hz) (mem_filter.mpr ⟨mem_univ _,hL⟩)
  have hL := card_le_card left
  have hR := card_le_card right
  rw [card_map] at hL hR
  have hc := card_add_card_compl S
  omega

/-- A feasible suffix rank increment between differently labelled prefix words
requires one missing endpoint in each of a collection of disjoint pairs. -/
theorem jump_cost (B : Finset (Word (a+b))) (f : Word a → Phase k)
    (sep : KSeparated (B : Set (Word (a+b))) k) {x x' : Word a} (le : x ≤ x') (ne : x ≠ x')
    {d g : ℕ} (room : k+d ≤ b) (short : hammingDistance x x' + d ≤ k)
    (capacity : g ≤ 3*d) (gap : f x + (g : Phase k) = f x') :
    4^(b-k-d) ≤ (holes B f x).card + (holes B f x').card := by
  obtain ⟨e, rfl⟩ : ∃ e, b = (e+k)+d := ⟨b-k-d,by omega⟩
  obtain ⟨w,hw⟩ := rank_realized capacity
  choose tune ht using fun q : Word e ↦ phase_realized (f x - phase k q)
  let shared (q : Word e) := (standard e k).equiv (q,tune q)
  have shared_phase (q : Word e) : phase k (shared q) = f x := by
    change phase k ((standard e k).equiv _) = _
    rw [phase_pair,ht]; abel
  have shared_inj : Function.Injective shared := by
    intro q q' eq
    exact congrArg Prod.fst ((standard e k).equiv.injective eq)
  let side (v : Word d) : Word e ↪ Word ((e+k)+d) :=
    ⟨fun q ↦ (standard (e+k) d).equiv (shared q,v), fun _ _ eq ↦
      shared_inj (congrArg Prod.fst ((standard (e+k) d).equiv.injective eq))⟩
  have sz : ((e+k)+d)-k-d = e := by omega
  rw [sz,← word_card]
  apply count_holes (side ⊥) (side w)
  intro q
  have base : phase k (side ⊥ q) = f x := by
    change phase k ((standard (e+k) d).equiv _) = _
    rw [phase_pair,shared_phase]; simp [phase,zero_rank]
  have tip : phase k (side w q) = f x' := by
    change phase k ((standard (e+k) d).equiv _) = _
    rw [phase_pair,shared_phase]; exact (show phase k w = (g : Phase k) by rw [phase,hw]) ▸ gap
  simp only [holes,mem_filter,mem_family,base,tip,true_and]
  by_contra! both
  have order : side ⊥ q ≤ side w q :=
    ((standard (e+k) d).le_iff ..).mpr ⟨le_rfl,bot_le⟩
  apply (Nat.not_lt_of_ge short)
  have far := sep both.1 both.2 (((standard a ((e+k)+d)).le_iff ..).mpr ⟨le,order⟩)
    (fun eq ↦ ne (congrArg Prod.fst ((standard a ((e+k)+d)).equiv.injective eq)))
  rw [Blocks.dist_eq] at far
  have bound : hammingDistance (side ⊥ q) (side w q) ≤ d := by
    change hammingDistance ((standard (e+k) d).equiv _) ((standard (e+k) d).equiv _) ≤ _
    rw [Blocks.dist_eq,Eventual.dist_self,zero_add]
    exact dist_le _ _
  omega

/-- The prescribed phases specify a unique set, regardless of the holes in B. -/
def prescribed (f : Word a → Phase k) : Finset (Word (a+b)) :=
  univ.filter fun z ↦ phase k ((standard a b).equiv.symm z).2 = f ((standard a b).equiv.symm z).1

@[simp] theorem mem_prescribed (f : Word a → Phase k) (x : Word a) (y : Word b) :
    (standard a b).equiv (x,y) ∈ prescribed f ↔ phase k y = f x := by simp [prescribed]

/-- If no two comparable sections can afford the jump cost, all the prescribed
phases agree with one ordinary global rank residue. -/
theorem coherent (B : Finset (Word (a+b))) (f : Word a → Phase k)
    (hk : 2 ≤ k) (room : 2*k-1 ≤ b) (sep : KSeparated (B : Set (Word (a+b))) k)
    (few : ∀ x x' : Word a, x ≤ x' → x ≠ x' → hammingDistance x x' ≤ k →
      (holes B f x).card + (holes B f x').card < 4^(b+hammingDistance x x'-2*k)) :
    ∃ r, prescribed (b := b) f = family (a+b) k r := by
  let colour (z : Word (a+b)) : Phase k :=
    phase k ((standard a b).equiv.symm z).2 - f ((standard a b).equiv.symm z).1
  have colours (s : Phase k) : KSeparated {z | colour z = s} k := by
    rintro _ _ hx hy le ne
    rename_i z z'
    obtain ⟨⟨x,y⟩,rfl⟩ := (standard a b).equiv.surjective z
    obtain ⟨⟨x',y'⟩,rfl⟩ := (standard a b).equiv.surjective z'
    obtain ⟨xp,yp⟩ := ((standard a b).le_iff ..).mp le
    simp only [Set.mem_ofPred_eq,colour,Equiv.symm_apply_apply] at hx hy
    rw [Blocks.dist_eq]
    by_contra! near
    by_cases same : x=x'
    · subst x'
      have eq : y=y' := phase_inj_on_comparable yp (by omega) (sub_left_inj.mp (hx.trans hy.symm))
      exact ne (by rw [eq])
    · have pd : 0 < hammingDistance x x' := by
        obtain ⟨i,hi⟩ := Function.ne_iff.mp same
        exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      have mono := rank_mono yp
      have capacity := rank_sub_le_hammingDistance_mul y y' yp
      have inc : phase k y' = phase k y + ((rank y' - rank y : ℕ) : Phase k) := by
        unfold phase
        rw [Nat.cast_sub mono]; abel
      have gap : f x + ((rank y'- rank y : ℕ) : Phase k) = f x' := by
        rw [inc] at hy
        have eq := hx.trans hy.symm
        abel_nf at eq ⊢
        linear_combination -eq
      have low := jump_cost B f sep xp same (d := hammingDistance y y') (by omega) near
        (by simpa [Nat.mul_comm] using capacity) gap
      have high := few x x' xp same (by omega)
      have power : 4^(b+hammingDistance x x'-2*k) ≤ 4^(b-k-hammingDistance y y') := by
        apply Nat.pow_le_pow_right (by omega); omega
      omega
  obtain ⟨r,hr⟩ := colour_class_eq_residue hk (by omega) colour (ZMod.card _) colours 0
  refine ⟨r, ?_⟩
  simpa only [prescribed,colour,sub_eq_zero] using hr

/-- Every vertex belongs to a full test as soon as there are k coordinates. -/
theorem test_at {n : ℕ} (hn : k ≤ n) (x : Word n) : ∃ T, Test k T ∧ x ∈ T := by
  obtain ⟨m,rfl⟩ : ∃ m, n=k+m := ⟨n-k,by omega⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := (standard k m).equiv.surjective x
  obtain ⟨T,ht,hu⟩ := test_through u
  exact ⟨_,(standard k m).left_test v ht,mem_map.mpr ⟨u,hu,rfl⟩⟩

/-- Each ordinary residue is inclusion-maximal among separated families. -/
theorem eq_of_contains_residue {n : ℕ} (hn : k ≤ n) (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (r : Phase k) (sub : family n k r ⊆ B) :
    B = family n k r := by
  refine Subset.antisymm (fun x hx ↦ ?_) sub
  obtain ⟨T,ht,hxT⟩ := test_at hn x
  obtain ⟨y,hyT,hy⟩ := ht.phase_exists r
  have h := card_le_one.mp (ht.card_separated sep) x (mem_filter.mpr ⟨hxT,hx⟩)
    y (mem_filter.mpr ⟨hyT,sub (mem_family.mpr hy)⟩)
  exact h ▸ mem_family.mpr hy

/-- A separated family containing one full suffix residue in each prefix
section must be exactly a global residue, for arbitrary prefix dimension. -/
theorem full_sections (B : Finset (Word (a+b))) (f : Word a → Phase k)
    (hk : 2 ≤ k) (room : 2*k-1 ≤ b) (sep : KSeparated (B : Set (Word (a+b))) k)
    (full : prescribed (b := b) f ⊆ B) : ∃ r, B = family (a+b) k r := by
  have empty (x : Word a) : holes B f x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hm,hout⟩ := mem_filter.mp hy
    exact hout (full ((mem_prescribed f x y).mpr (mem_family.mp hm)))
  obtain ⟨r,hr⟩ := coherent B f hk room sep (fun x x' _ _ _ ↦ by simp [empty])
  exact ⟨r,eq_of_contains_residue (by omega) B sep r (hr ▸ full)⟩

/-- Cardinality and both equality cases under the full-section hypothesis. -/
theorem extremal_full_sections (B : Finset (Word (a+b))) (f : Word a → Phase k)
    (hk : 2 ≤ k) (room : 2*k-1 ≤ b) (sep : KSeparated (B : Set (Word (a+b))) k)
    (full : prescribed (b := b) f ⊆ B) :
    B.card ≤ (lowerResidueFinset (a+b) 3 k).card ∧
      (B.card = (lowerResidueFinset (a+b) 3 k).card →
        B = lowerResidueFinset (a+b) 3 k ∨ B = upperResidueFinset (a+b) 3 k) := by
  obtain ⟨r,hr⟩ := full_sections B f hk room sep full
  rw [hr]
  exact largest_residue hk (by omega) r

end
end WeightedChains.DThree.SectionPhases
