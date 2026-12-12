import WeightedChains.DThree.ExchangeMajority
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite projection bound for separated-family exchanges.
The proof sums the elementary inequality log(t) ≤ t−1 on fibres. -/
namespace WeightedChains.DThree.ProjectionEntropy
open Finset Real
open WeightedChains.Cube WeightedChains.DThree.Eventual

variable {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

private def cell (X : Finset α) (f : α → β) (x : α) := X.filter (fun y ↦ f y = f x)
private noncomputable def information (X : Finset α) (f : α → β) :=
  ∑ x ∈ X, Real.log ((cell X f x).card : ℝ)

private theorem has_self {X : Finset α} {f : α → β} {x : α} (hx : x ∈ X) :
    0 < (cell X f x).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

private theorem log_bound (A : Finset α) (w : α → ℝ) (pos : ∀ x ∈ A, 0 < w x)
    (small : ∑ x ∈ A, w x ≤ A.card) : ∑ x ∈ A, Real.log (w x) ≤ 0 := by
  calc
    _ ≤ ∑ x ∈ A, (w x - 1) := sum_le_sum fun x hx ↦ log_le_sub_one_of_pos (pos x hx)
    _ ≤ 0 := by simpa [sum_sub_distrib] using sub_nonpos.mpr small

private theorem count_to_information (X : Finset α) (f : α → β) (q : ℕ) (hq : 0 < q)
    (small : q * (X.image f).card ≤ X.card) :
    X.card * Real.log q ≤ information X f := by
  classical
  have regroup :
      ∑ x ∈ X, (q : ℝ) / (cell X f x).card = (X.image f).card * q := by
    rw [← sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem f hx : ∀ x ∈ X, f x ∈ X.image f)]
    trans ∑ _ ∈ X.image f, (q : ℝ)
    · refine sum_congr rfl fun b hb ↦ ?_
      let A := X.filter (fun x ↦ f x = b)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      have pos : (A.card : ℝ) ≠ 0 := by exact_mod_cast (has_self (f:=f) hz).ne'
      calc
        _ = ∑ _ ∈ A, (q : ℝ) / A.card := by
          apply sum_congr rfl; intro x hx
          have same : f x = f z := (mem_filter.mp hx).2
          simp only [cell,same,A]
        _ = _ := by simp only [sum_const,nsmul_eq_mul]; field_simp
    · simp
  have bound := log_bound X (fun x ↦ (q:ℝ)/(cell X f x).card)
    (fun x hx ↦ div_pos (by exact_mod_cast hq) (by exact_mod_cast has_self (f:=f) hx))
    (regroup.le.trans (by exact_mod_cast (Nat.mul_comm _ _ ▸ small)))
  have eq : ∑ x ∈ X, Real.log ((q:ℝ)/(cell X f x).card) =
      X.card * Real.log q - information X f := by
    rw [information, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    apply sum_congr rfl; intro x hx
    exact log_div (by exact_mod_cast hq.ne') (by exact_mod_cast (has_self (f:=f) hx).ne')
  linarith

/-- Conditioning on all other blocks gives no more uncertainty than
conditioning on a specified collection of earlier blocks. -/
private theorem step (X : Finset α) (f : α → β) (a : α → γ) (b : α → δ)
    (fa : ∀ x y, f x = f y → a x = a y) (ba : ∀ x y, b x = b y → a x = a y)
    (unique : ∀ x y, f x = f y → b x = b y → x = y) :
    information X f + information X b ≤ information X a := by
  classical
  let term (x : α) := Real.log ((cell X f x).card : ℝ) +
    Real.log ((cell X b x).card : ℝ) - Real.log ((cell X a x).card : ℝ)
  suffices goal : ∑ x ∈ X, term x ≤ 0 by
    simpa [term,information,sum_add_distrib,sum_sub_distrib,sub_nonpos] using goal
  rw [← sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem f hx : ∀ x ∈ X, f x ∈ X.image f)]
  apply sum_nonpos
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  let A := cell X f z
  let P := cell X a z
  have aPos : 0 < (A.card : ℝ) := by exact_mod_cast has_self (f:=f) hz
  have pPos : 0 < (P.card : ℝ) := by exact_mod_cast has_self (f:=a) hz
  have total : ∑ x ∈ A, (cell X b x).card ≤ P.card := by
    rw [← card_biUnion]
    · apply card_le_card
      intro y hy
      obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(ba _ _ (mem_filter.mp hy).2).trans
        (fa _ _ (mem_filter.mp hx).2)⟩
    · intro x hx y hy ne
      apply disjoint_left.mpr
      intro v vx vy
      exact ne (unique _ _ ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
        ((mem_filter.mp vx).2.symm.trans (mem_filter.mp vy).2))
  let w (x : α) := A.card * ((cell X b x).card : ℝ) / P.card
  have small : ∑ x ∈ A, w x ≤ A.card := by
    have sum_le : ∑ x ∈ A, ((cell X b x).card : ℝ) ≤ P.card := by exact_mod_cast total
    simp only [w,← sum_div,← mul_sum]
    exact (div_le_iff₀ pPos).2 (mul_le_mul_of_nonneg_left sum_le aPos.le)
  calc
    _ = ∑ x ∈ A, Real.log (w x) := by
      apply sum_congr rfl; intro x hx
      have fx := (mem_filter.mp hx).2
      have ax := fa _ _ fx
      have bx : 0 < ((cell X b x).card : ℝ) := by exact_mod_cast has_self (f:=b) (mem_filter.mp hx).1
      dsimp only [w]
      rw [log_div (mul_pos aPos bx).ne' pPos.ne',log_mul aPos.ne' bx.ne']
      simp only [term,cell,A,P,fx,ax]
    _ ≤ 0 := log_bound A w (fun x hx ↦ div_pos (mul_pos aPos (by
      exact_mod_cast has_self (f:=b) (mem_filter.mp hx).1)) pPos) small

variable {n : ℕ}
section
variable {δ : Type*} [DecidableEq δ]

omit [DecidableEq δ] in
def restriction (S : Finset (Fin n)) (x : Fin n → δ) (i : S) := x i

omit [DecidableEq δ] in
private theorem same_iff {S : Finset (Fin n)} {x y : Fin n → δ} :
    restriction S x = restriction S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro eq i hi; exact congrFun eq ⟨i,hi⟩
  · intro eq; funext i; exact eq i i.property

private theorem block_step (X : Finset (Fin n → δ)) (S T : Finset (Fin n)) (h : Disjoint S T) :
    information X (restriction Tᶜ) + information X (restriction (S ∪ T)) ≤
      information X (restriction S) := by
  apply step
  · intro x y eq; apply same_iff.mpr; intro i hi
    exact same_iff.mp eq i (mem_compl.mpr fun ht ↦ disjoint_left.mp h hi ht)
  · intro x y eq; apply same_iff.mpr; intro i hi
    exact same_iff.mp eq i (mem_union_left _ hi)
  · intro x y f b; funext i; by_cases hi : i ∈ T
    · exact same_iff.mp b i (mem_union_right _ hi)
    · exact same_iff.mp f i (mem_compl.mpr hi)

private theorem accumulate (X : Finset (Fin n → δ)) (q : ℕ) (hq : 0 < q)
    (blocks : List (Finset (Fin n))) (separate : blocks.Pairwise Disjoint)
    (counts : ∀ T ∈ blocks, q * (X.image (restriction Tᶜ)).card ≤ X.card)
    (S : Finset (Fin n)) (away : ∀ T ∈ blocks, Disjoint S T) :
    (blocks.length : ℝ) * (X.card * Real.log q) ≤ information X (restriction S) := by
  induction blocks generalizing S with
  | nil =>
    simpa [information] using sum_nonneg (s := X) (fun x _ ↦ log_natCast_nonneg (cell X (restriction S) x).card)
  | cons T L ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp separate
    have prev := ih tl (fun t ht ↦ counts t (by simp [ht])) (S ∪ T) (by
      intro t ht; exact Disjoint.sup_left (away t (by simp [ht])) (hd t ht))
    have last := block_step X S T (away T (by simp))
    have lower := count_to_information X (restriction Tᶜ) q hq (counts T (by simp))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

/-- Disjoint free coordinate blocks with average occupied-fibre size at
least q force at least q to the number of blocks many words. -/
theorem projection_power (X : Finset (Fin n → δ)) (hX : X.Nonempty) (q : ℕ) (hq : 0 < q)
    (blocks : List (Finset (Fin n))) (separate : blocks.Pairwise Disjoint)
    (counts : ∀ T ∈ blocks, q * (X.image (restriction Tᶜ)).card ≤ X.card) :
    q ^ blocks.length ≤ X.card := by
  have prev := accumulate X q hq blocks separate counts ∅ (by simp)
  have e (x : Fin n → δ) : cell X (restriction (∅ : Finset (Fin n))) x = X := by
    apply filter_true_of_mem; intro y _
    apply same_iff.mpr; simp
  simp only [information,e,sum_const,nsmul_eq_mul] at prev
  have pos : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hX
  have lg : (blocks.length : ℝ) * Real.log q ≤ Real.log X.card :=
    (mul_le_mul_iff_right₀ pos).mp (by nlinarith only [prev])
  have := (log_le_log_iff (pow_pos (by exact_mod_cast hq : (0:ℝ)<q) _) pos).mp
    ((log_pow (q : ℝ) blocks.length).symm ▸ lg : Real.log ((q:ℝ)^blocks.length) ≤ _)
  exact_mod_cast this


end

/-- If a family is at least as large as the target phase and uses an
outsider, every disjoint block of size at least k+q−1 contributes a
factor q to the minimum number of outsiders. -/
theorem block_distance {k : ℕ} (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (r : Phase k)
    (competitive : (family n k r).card ≤ B.card) (other : B ≠ family n k r)
    (q : ℕ) (hq : 0 < q) (blocks : List (Finset (Fin n)))
    (separate : blocks.Pairwise Disjoint) (width : ∀ T ∈ blocks, k+q ≤ T.card+1) :
    q^blocks.length ≤ (B \ family n k r).card := by
  let A := family n k r
  have X : (B \ A).Nonempty := by
    by_contra! empty
    have sub : B ⊆ A := sdiff_eq_empty_iff_subset.mp empty
    exact other (eq_of_subset_of_card_le sub competitive)
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm] at hA
  have budget : (A \ B).card ≤ (B \ A).card := by change A.card ≤ B.card at competitive; omega
  apply projection_power _ X _ hq blocks separate
  intro T hT
  have big := width T hT
  have total : Tᶜ.card + T.card = n := by simp
  have holes := ExchangeMajority.projection_holes B sep r Tᶜ (by omega)
  exact (Nat.mul_le_mul_right _ (show q ≤ n-Tᶜ.card-k+1 by omega)).trans (holes.trans budget)


/-- Logarithmic hole counts seen from each outsider in a coordinate
section. The section may have a different size at each exterior pattern. -/
noncomputable def sectionLog (X H : Finset (Word n)) (T : Finset (Fin n)) : ℝ :=
  ∑ x ∈ X, Real.log ((H.filter fun y ↦ restriction Tᶜ y = restriction Tᶜ x).card : ℝ)

private theorem sectionLog_le (X H : Finset (Word n)) (T : Finset (Fin n)) (budget : H.card ≤ X.card)
    (hit : ∀ x ∈ X, ∃ y ∈ H, restriction Tᶜ y = restriction Tᶜ x) :
    sectionLog X H T ≤ information X (restriction Tᶜ) := by
  classical
  let f := restriction (δ := Digit) Tᶜ
  let z (x : Word n) := (cell H f x).card
  have nz (x) (hx : x ∈ X) : 0 < (z x : ℝ) := by
    obtain ⟨y,hy,eq⟩ := hit x hx
    exact_mod_cast card_pos.mpr (show (cell H f x).Nonempty from ⟨y,mem_filter.mpr ⟨hy,eq⟩⟩)
  have sumBound : ∑ x ∈ X, (z x : ℝ)/(cell X f x).card ≤ H.card := by
    rw [← sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem f hx : ∀ x ∈ X, f x ∈ X.image f)]
    let count (a : ↥(Tᶜ) → Digit) := (H.filter fun y ↦ f y = a).card
    calc
      _ = ∑ a ∈ X.image f, (count a : ℝ) := by
        refine sum_congr rfl fun a ha ↦ ?_
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
        have ne : ((cell X f u).card : ℝ) ≠ 0 := by exact_mod_cast (has_self (f:=f) hu).ne'
        calc
          _ = ∑ _ ∈ cell X f u, (count (f u) : ℝ)/(cell X f u).card := by
            apply sum_congr rfl; intro x hx
            simp only [z,cell,count,(mem_filter.mp hx).2]
          _ = _ := by simp only [sum_const,nsmul_eq_mul]; field_simp
      _ ≤ _ := by
        exact_mod_cast (show ∑ a ∈ X.image f, count a ≤ H.card from
          (by unfold count; rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le ..))
  have cost := log_bound X (fun x ↦ (z x : ℝ)/(cell X f x).card)
    (fun x hx ↦ div_pos (nz x hx) (by exact_mod_cast has_self (f:=f) hx))
    (sumBound.trans (by exact_mod_cast budget))
  have logs : ∑ x ∈ X, Real.log ((z x : ℝ)/(cell X f x).card) =
      sectionLog X H T - information X f := by
    rw [sectionLog,information,←sum_sub_distrib]
    exact sum_congr rfl fun x hx ↦ log_div (nz x hx).ne' (by exact_mod_cast (has_self (f:=f) hx).ne')
  linarith

private theorem chain_information (X : Finset (Word n)) (L : List (Finset (Fin n)))
    (sep : L.Pairwise Disjoint) (S : Finset (Fin n)) (away : ∀ T ∈ L, Disjoint S T) :
    (L.map (fun T ↦ information X (restriction Tᶜ))).sum ≤ information X (restriction S) := by
  induction L generalizing S with
  | nil =>
    simpa [information] using sum_nonneg (s := X) (fun x _ ↦ log_natCast_nonneg (cell X (restriction S) x).card)
  | cons T L ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp sep
    have prev := ih tl (S ∪ T) (by
      intro t ht; exact Disjoint.sup_left (away t (by simp [ht])) (hd t ht))
    simp only [List.map_cons,List.sum_cons]
    exact (add_le_add_right prev (information X (restriction Tᶜ))).trans (block_step X S T (away T (by simp)))

/-- A competitive exchange must pay simultaneously for the number of actual
holes in each occupied section of every block. -/
theorem section_entropy (X H : Finset (Word n)) (budget : H.card ≤ X.card)
    (L : List (Finset (Fin n))) (dis : L.Pairwise Disjoint)
    (hit : ∀ T ∈ L, ∀ x ∈ X, ∃ y ∈ H, restriction Tᶜ y = restriction Tᶜ x) :
    (L.map (sectionLog X H)).sum ≤ X.card * Real.log X.card := by
  have first : (L.map (sectionLog X H)).sum ≤ (L.map
      (fun T ↦ information X (restriction Tᶜ))).sum := by
    induction L with
    | nil => simp
    | cons T L ih =>
      simp only [List.map_cons,List.sum_cons]
      apply add_le_add (sectionLog_le X H T budget (hit T (by simp)))
      exact ih (List.pairwise_cons.mp dis).2 (fun t ht ↦ hit t (by simp [ht]))
  have last := chain_information X L dis ∅ (by simp)
  have e (x : Word n) : cell X (restriction (∅ : Finset (Fin n))) x = X := by
    apply filter_true_of_mem; intro y _; apply same_iff.mpr; simp
  exact first.trans (by simpa only [information,e,sum_const,nsmul_eq_mul] using last)

/-- Partition the first d*b indices into d disjoint blocks of size b. -/
theorem exists_disjoint_blocks {n b d : ℕ} (fit : d*b ≤ n) :
    ∃ L : List (Finset (Fin n)), L.length=d ∧ L.Pairwise Disjoint ∧ ∀ T∈L, T.card=b := by
  let place (i : Fin d) : Fin b ↪ Fin n :=
    { toFun := fun j ↦ ⟨i.val*b+j.val, by
        have bound := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at bound
        have := j.isLt
        omega⟩
      inj' := fun j l eq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)) }
  let block (i : Fin d) := Finset.univ.map (place i)
  refine ⟨List.ofFn block,List.length_ofFn,List.pairwise_ofFn.mpr ?_,?_⟩
  · intro i j ij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v,_,eq⟩ := Finset.mem_map.mp hj
    have clash := congrArg Fin.val eq
    change j.val*b+v.val=i.val*b+u.val at clash
    have gap := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (show i.val < j.val from ij))
    rw [Nat.succ_mul] at gap
    have := u.isLt
    omega
  · intro T ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    simp [block]


/-- A numerical version of the disjoint-block bound. -/
theorem distance_of_fit {k d b : ℕ} (B : Finset (Word n))
    (sep : KSeparated (B : Set (Word n)) k) (r : Phase k)
    (competitive : (family n k r).card ≤ B.card) (other : B ≠ family n k r)
    (fit : d*b ≤ n) (kb : k ≤ b) :
    (b-k+1)^d ≤ (B \ family n k r).card := by
  obtain ⟨L,sz,dis,sizes⟩ := exists_disjoint_blocks fit
  have h := block_distance B sep r competitive other (b-k+1) (by omega) L dis
    (fun T hT ↦ by rw [sizes T hT]; omega)
  simpa only [sz] using h

/-- On the entire square sequence a competitive nontrivial exchange requires
exponentially many insertions. -/
theorem square_distance {k : ℕ} (B : Finset (Word (k^2)))
    (sep : KSeparated (B : Set (Word (k^2))) k) (r : Phase k)
    (competitive : (family (k^2) k r).card ≤ B.card) (other : B ≠ family (k^2) k r) :
    (k+1)^(k/2) ≤ (B \ family (k^2) k r).card := by
  have fit : (k/2)*(2*k) ≤ k^2 := by
    rw [← Nat.mul_assoc,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  simpa only [show 2*k-k+1=k+1 by omega] using
    distance_of_fit B sep r competitive other fit (by omega)

/-- At the eleventh square, the block bound requires a million
outsiders in any competitive nontrivial exchange. -/
theorem eleven_square_distance (B : Finset (Word 121))
    (sep : KSeparated (B : Set (Word 121)) 11) (r : Phase 11)
    (competitive : (family 121 11 r).card ≤ B.card) (other : B ≠ family 121 11 r) :
    1000000 ≤ (B \ family 121 11 r).card :=
  distance_of_fit (d := 6) (b := 20) B sep r competitive other (by norm_num) (by norm_num)

end WeightedChains.DThree.ProjectionEntropy
