import WeightedChains.DThree.SectionBlocks
import WeightedChains.DThree.ResidueEdits

/-! Coherence after deleting a small number of arbitrary prefix sections. -/
namespace WeightedChains.DThree.SectionPhases
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section
variable {a b k : ℕ}

/-- Separation restricted to prescribed phases whose prefix lies outside E. -/
private def Away (k b : ℕ) {a : ℕ} (E : Finset (Word a)) (f : Word a → Phase k) : Prop :=
  ∀ {x x' : Word a} {y y' : Word b}, x∉E → x'∉E → phase k y=f x → phase k y'=f x' →
    x≤x' → y≤y' → hammingDistance x x'+hammingDistance y y'≤k → x=x' ∧ y=y'

private theorem phase_exists_here (kb : k ≤ b) (r : Phase k) : ∃ y : Word b, phase k y=r := by
  obtain ⟨y,h⟩ := rank_realized (show r.val≤3*b by have := ZMod.val_lt r; omega)
  exact ⟨y,by simp [phase,h]⟩

private theorem complete_scores (hk : 2 ≤ k) (ka : k ≤ a) (kb : k ≤ b)
    (f : Word a → Phase k) (away : Away k b ∅ f) : ∃ r, ∀ x, phase k x + f x = r := by
  let P := standard a b
  have sep : KSeparated (prescribed (b:=b) f : Set (Word (a+b))) k := by
    intro z z' hz hz' le ne
    obtain ⟨⟨x,y⟩,rfl⟩ := P.equiv.surjective z
    obtain ⟨⟨x',y'⟩,rfl⟩ := P.equiv.surjective z'
    obtain ⟨xx,yy⟩ := (P.le_iff ..).mp le
    by_contra! near
    rw [P.dist_eq] at near
    obtain ⟨rfl,rfl⟩ := away (notMem_empty _) (notMem_empty _) ((mem_prescribed ..).mp hz)
      ((mem_prescribed ..).mp hz') xx yy near
    exact ne rfl
  obtain ⟨r,hr⟩ := coherent_of_full_suffix hk kb (by omega) f sep
  refine ⟨r,fun x ↦ ?_⟩
  obtain ⟨w,hw⟩ := phase_exists_here kb (f x)
  have inside := (mem_prescribed f x w).mpr hw
  rwa [hr,mem_family,phase_pair,hw] at inside

/-- Two distinct-coordinate slices share more than a−2 prefixes. -/
private theorem shared_prefix {a : ℕ} (E : Finset (Word a)) (few : E.card ≤ a-2)
    {i j : Fin a} (ne : i≠j) (d e : Digit) : ∃ x : Word a, x∉E ∧ x i=d ∧ x j=e := by
  let vals (l : Fin a) : Finset Digit := if l=i then {d} else if l=j then {e} else univ
  let C := Fintype.piFinset vals
  have size : C.card=4^(a-2) := by
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ l : Fin a, (if l ∈ ({i,j} : Finset (Fin a))ᶜ then 4 else 1) := by
        apply prod_congr rfl
        intro l _
        by_cases li : l=i <;> by_cases lj : l=j <;> simp [vals,li,lj,ne.symm]
      _ = _ := by
        simp only [prod_ite,prod_const,one_pow,mul_one,filter_mem_eq_inter,univ_inter,card_compl,
          Fintype.card_fin,card_pair ne]
  have sub : ¬C⊆E := by
    intro h; have := card_le_card h; rw [size] at this
    have cap : a-2 < 4^(a-2) := Nat.lt_pow_self (by norm_num); omega
  obtain ⟨x,hx,out⟩ := not_subset.mp sub
  have hd := (Fintype.mem_piFinset.mp hx) i
  have he := (Fintype.mem_piFinset.mp hx) j
  exact ⟨x,out,by simpa [vals] using hd,by simpa [vals,Ne.symm ne] using he⟩

/-- Excepted rows do not disconnect the rank-phase labels of the other rows. -/
private theorem scores_away (hk : 2 ≤ k) (kb : k ≤ b) (a : ℕ) (ka : k ≤ a)
    (E : Finset (Word a)) (few : E.card ≤ a-k) (f : Word a → Phase k)
    (away : Away k b E f) : ∃ r, ∀ x ∉ E, phase k x + f x = r := by
  classical
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases empty : E=∅
    · subst E
      obtain ⟨r,hr⟩ := complete_scores hk ka kb f away
      exact ⟨r,fun x _ ↦ hr x⟩
    have nonempty := nonempty_iff_ne_empty.mpr empty
    have pos := card_pos.mpr nonempty
    have room : k ≤ a := by omega
    let thin (i : Fin (a+1)) (d : Digit) := ∃ e ∈ E, e i≠d
    have slice (i : Fin (a+1)) (d : Digit) (h : thin i d) :
        ∃ r, ∀ x ∉ E, x i=d → phase k x+f x=r := by
      let incl (u : Word a) := i.insertNth (α := fun _ ↦ Digit) d u
      let S := E.filter fun z ↦ z i=d
      let V := S.image (fun z : Word (a+1) ↦ i.removeNth z)
      have mem (u : Word a) : u∈V ↔ incl u∈E := by
        constructor
        · intro hu
          obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
          obtain ⟨out,eq⟩ := mem_filter.mp hz
          change i.insertNth (α := fun _ ↦ Digit) d (i.removeNth z)∈E
          rwa [← eq,Fin.insertNth_self_removeNth]
        · intro hu
          exact mem_image.mpr ⟨incl u,mem_filter.mpr ⟨hu,by simp [incl]⟩,by simp [incl]⟩
      have count : V.card ≤ a-k := by
        obtain ⟨w,hw,ne⟩ := h
        have no : w∉S := fun h ↦ ne (mem_filter.mp h).2
        have sub : S⊆E.erase w := fun v hv ↦ mem_erase.mpr
          ⟨fun eq ↦ no (eq ▸ hv),(mem_filter.mp hv).1⟩
        have le := card_le_card sub
        rw [card_erase_of_mem hw] at le
        have le' : V.card ≤ S.card := card_image_le
        omega
      have smaller : Away k b V (fun u ↦ f (incl u)) := by
        intro x x' y y' hx hx' fy fy' xx yy short
        obtain ⟨h1,h2⟩ := away (fun h ↦ hx ((mem _).mpr h)) (fun h ↦ hx' ((mem _).mpr h))
          fy fy' ((le_insert i d d x x').mpr ⟨le_rfl,xx⟩) yy
          (by simpa only [incl,dist_insert,if_neg (not_not.mpr rfl),zero_add] using short)
        exact ⟨Fin.insertNth_injective2 h1 |>.2,h2⟩
      obtain ⟨r,hr⟩ := ih room V count (fun u ↦ f (incl u)) smaller
      refine ⟨(d.val : Phase k)+r,fun x hx eq ↦ ?_⟩
      have ins : incl (i.removeNth x)=x := by simpa only [incl,← eq] using i.insertNth_self_removeNth x
      have he := hr (i.removeNth x) (fun h ↦ hx (ins ▸ (mem _).mp h))
      change phase k (i.removeNth x)+f (incl (i.removeNth x))=r at he
      have ph : phase k (incl (i.removeNth x)) = (d.val : Phase k)+phase k (i.removeNth x) := by
        simp only [incl,phase,rank_insert,Nat.cast_add]
      rw [ins] at he ph; rw [ph]; linear_combination he
    choose label labels using slice
    have different {i j : Fin (a+1)} {d e : Digit} (h : thin i d) (g : thin j e) (ne : i≠j) :
        label i d h = label j e g := by
      obtain ⟨x,out,di,dj⟩ := shared_prefix E (by omega) ne d e
      exact (labels i d h x out di).symm.trans (labels j e g x out dj)
    have some_thin (i : Fin (a+1)) : ∃ d, thin i d := by
      obtain ⟨z,hz⟩ := nonempty
      by_cases eq : z i=0
      · exact ⟨1,z,hz,by rw [eq]; norm_num⟩
      · exact ⟨0,z,hz,eq⟩
    have same {i j : Fin (a+1)} {d e : Digit} (h : thin i d) (g : thin j e) :
        label i d h = label j e g := by
      by_cases ne : i=j
      · subst j
        let _ : NeZero a := ⟨by omega⟩
        obtain ⟨j,nj⟩ := exists_ne i
        obtain ⟨v,hv⟩ := some_thin j
        exact (different h hv nj.symm).trans (different hv g nj)
      · exact different h g ne
    obtain ⟨v,hv⟩ := some_thin 0
    refine ⟨label 0 v hv,fun x hx ↦ ?_⟩
    obtain ⟨z,hz⟩ := nonempty
    have not_eq : z≠x := fun e ↦ hx (e ▸ hz)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp not_eq
    have h : thin i (x i) := ⟨z,hz,hi⟩
    exact (labels i (x i) h x hx rfl).trans (same h hv)

/-- If at most a−k of the prefix sections are exceptional, the whole
separated family is contained in an ordinary rank phase. Each other
section may prescribe its own complete suffix phase. -/
theorem subset_residue_of_exceptional_sections (B : Finset (Word (a+b))) (E : Finset (Word a))
    (f : Word a → Phase k) (hk : 2 ≤ k) (ka : k ≤ a) (kb : k ≤ b) (few : E.card ≤ a-k)
    (sep : KSeparated (B : Set (Word (a+b))) k)
    (full : ∀ x ∉ E, ∀ y : Word b, phase k y=f x → (standard a b).equiv (x,y)∈B) :
    ∃ r, B ⊆ family (a+b) k r := by
  classical
  let P := standard a b
  have away : Away k b E f := by
    intro x x' y y' hx hx' fy fy' xx yy near
    by_contra h
    have ne : P.equiv (x,y)≠P.equiv (x',y') := fun e ↦ h (Prod.mk.inj (P.equiv.injective e))
    have far := sep (full x hx y fy) (full x' hx' y' fy') ((P.le_iff ..).mpr ⟨xx,yy⟩) ne
    rw [P.dist_eq] at far; omega
  obtain ⟨r,hr⟩ := scores_away hk kb a ka E few f away
  refine ⟨r,fun z hz ↦ ?_⟩
  obtain ⟨⟨x,y⟩,rfl⟩ := P.equiv.surjective z
  let T := univ.filter fun u : Word a ↦ P.equiv (u,y)∈B
  have proper : KSeparated (T : Set (Word a)) k := by
    intro u v hu hv le ne
    have far := sep (mem_filter.mp hu).2 (mem_filter.mp hv).2 ((P.le_iff ..).mpr ⟨le,le_rfl⟩)
      (fun e ↦ ne (congrArg Prod.fst (P.equiv.injective e)))
    simpa only [P.dist_eq,Eventual.dist_self,add_zero] using far
  have missing : family a k (r-phase k y) \ T ⊆ E := by
    intro u hu
    obtain ⟨phase_u,absent⟩ := mem_sdiff.mp hu
    have pu := mem_family.mp phase_u
    by_contra notin
    have score := hr u notin
    have fy : phase k y=f u := by linear_combination -score+pu
    exact absent (mem_filter.mpr ⟨mem_univ _,full u notin y fy⟩)
  have belongs : x∈family a k (r-phase k y) := by
    by_contra outside
    have cost := ResidueEdits.holes_of_outsider T proper ka (r-phase k y)
      (x:=x) (mem_filter.mpr ⟨mem_univ _,hz⟩) outside
    have bound := card_le_card missing
    omega
  rw [mem_family,phase_pair]
  have eq := mem_family.mp belongs
  linear_combination eq

/-- The conjectured maximum and all its equality cases follow when all but
at most a−k of the prefix sections contain full suffix phases. -/
theorem extremal_of_exceptional_sections (B : Finset (Word (a+b))) (E : Finset (Word a))
    (f : Word a → Phase k) (hk : 2 ≤ k) (ka : k ≤ a) (kb : k ≤ b) (few : E.card ≤ a-k)
    (sep : KSeparated (B : Set (Word (a+b))) k)
    (full : ∀ x ∉ E, ∀ y : Word b, phase k y=f x → (standard a b).equiv (x,y)∈B) :
    B.card ≤ (lowerResidueFinset (a+b) 3 k).card ∧
      (B.card = (lowerResidueFinset (a+b) 3 k).card →
        B=lowerResidueFinset (a+b) 3 k ∨ B=upperResidueFinset (a+b) 3 k) := by
  obtain ⟨r,sub⟩ := subset_residue_of_exceptional_sections B E f hk ka kb few sep full
  obtain ⟨bound,eq⟩ := largest_residue hk (show 2 ≤ a+b by omega) r
  have le := card_le_card sub
  refine ⟨le.trans bound,fun hf ↦ ?_⟩
  have same : B=family (a+b) k r := eq_of_subset_of_card_le sub (by omega)
  rw [same] at hf ⊢
  exact eq hf


end
end WeightedChains.DThree.SectionPhases
