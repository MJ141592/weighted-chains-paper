import WeightedChains.DThree.Eventual.Tests

/-! Coordinate projections that distinguish a finite family of words. -/

namespace WeightedChains.DThree.ExchangeMajority

open Finset
open scoped Classical

private theorem insert_separates {ι α : Type*} {A : Finset (ι → α)} {x : ι → α}
    {S : Finset ι}
    (old : ∀ u ∈ A, ∀ v ∈ A, (∀ i ∈ S, u i = v i) → u = v)
    (fresh : ∀ u ∈ A, ¬ ∀ i ∈ S, x i = u i) :
    ∀ u ∈ insert x A, ∀ v ∈ insert x A, (∀ i ∈ S, u i = v i) → u = v := by
  classical
  intro u hu v hv agree
  rcases mem_insert.mp hu with ux | ua
  · rcases mem_insert.mp hv with vx | va
    · exact ux.trans vx.symm
    · rw [ux] at agree
      exact (fresh v va agree).elim
  · rcases mem_insert.mp hv with vx | va
    · rw [vx] at agree
      exact (fresh u ua (fun i hi ↦ (agree i hi).symm)).elim
    · exact old u ua v va agree

/-- At most m−1 coordinates distinguish any m words, including the empty
and singleton cases. -/
theorem separating_coordinates {ι α : Type*} (A : Finset (ι → α)) :
    ∃ S : Finset ι, S.card ≤ A.card - 1 ∧
      ∀ x ∈ A, ∀ y ∈ A, (∀ i ∈ S, x i = y i) → x = y := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | insert x A hx ih =>
    obtain ⟨S,hs,sep⟩ := ih
    rw [card_insert_of_notMem hx]
    by_cases hit : ∃ y ∈ A, ∀ i ∈ S, x i = y i
    · obtain ⟨y,hy,agree⟩ := hit
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (show x ≠ y from fun h ↦ hx (h ▸ hy))
      refine ⟨insert j S,?_,insert_separates ?_ ?_⟩
      · have := card_insert_le j S
        have := card_pos.mpr ⟨y,hy⟩
        omega
      · intro u hu v hv e
        exact sep u hu v hv (fun i hi ↦ e i (mem_insert_of_mem hi))
      · intro u hu e
        have h : y = u := sep y hy u hu (fun i hi ↦ (agree i hi).symm.trans (e i (mem_insert_of_mem hi)))
        exact hj (h ▸ e j (mem_insert_self ..))
    · exact ⟨S,by omega,insert_separates sep (fun u hu e ↦ hit ⟨u,hu,e⟩)⟩


/-- A binary decision tree on the words gives each word its own coordinate
support. Two different words disagree on a coordinate read on both paths.
The sum of the path lengths is largest for successive singleton splits. -/
theorem separating_supports {ι α : Type*} (A : Finset (ι → α)) (ne : A.Nonempty) :
    ∃ S : (ι → α) → Finset ι,
      (∀ x ∈ A, (S x).card ≤ A.card-1) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ i ∈ S x, i ∈ S y ∧ x i ≠ y i) ∧
      2*(∑ x ∈ A, (S x).card) ≤ A.card*(A.card+1)-2 := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases small : A.card ≤ 1
    · refine ⟨fun _ ↦ ∅,by simp,?_,by simp⟩
      intro x hx y hy h
      exact (h (card_le_one.mp small x hx y hy)).elim
    obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (by omega : 1 < A.card)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
    let p (u : ι → α) := u j = x j
    let L := A.filter p
    let R := A.filter (fun u ↦ ¬p u)
    have xl : x ∈ L := mem_filter.mpr ⟨hx,rfl⟩
    have yr : y ∈ R := mem_filter.mpr ⟨hy,Ne.symm hj⟩
    have al : L.card+R.card=A.card := card_filter_add_card_filter_not ..
    have lp := card_pos.mpr (show L.Nonempty from ⟨x,xl⟩)
    have rp := card_pos.mpr (show R.Nonempty from ⟨y,yr⟩)
    have hL : L ⊂ A := ssubset_of_subset_of_ne (filter_subset ..) (fun e ↦ by rw [e] at al; omega)
    have hR : R ⊂ A := ssubset_of_subset_of_ne (filter_subset ..) (fun e ↦ by rw [e] at al; omega)
    obtain ⟨sl,bl,dl,tl⟩ := ih L hL ⟨x,xl⟩
    obtain ⟨sr,br,dr,tr⟩ := ih R hR ⟨y,yr⟩
    let S (u : ι → α) := insert j (if p u then sl u else sr u)
    have lside {u} (hu : u ∈ L) : S u = insert j (sl u) := by
      simp [S,(mem_filter.mp hu).2]
    have rside {u} (hu : u ∈ R) : S u = insert j (sr u) := by
      simp [S,(mem_filter.mp hu).2]
    have lcost {u} (hu : u ∈ L) : (S u).card ≤ (sl u).card+1 := by rw [lside hu]; exact card_insert_le ..
    have rcost {u} (hu : u ∈ R) : (S u).card ≤ (sr u).card+1 := by rw [rside hu]; exact card_insert_le ..
    refine ⟨S,?_,?_,?_⟩
    · intro u hu
      by_cases same : p u
      · have m : u ∈ L := mem_filter.mpr ⟨hu,same⟩
        have := bl u m; have := lcost m; omega
      · have m : u ∈ R := mem_filter.mpr ⟨hu,same⟩
        have := br u m; have := rcost m; omega
    · intro u hu v hv different
      by_cases pu : p u <;> by_cases pv : p v
      · have m : u ∈ L := mem_filter.mpr ⟨hu,pu⟩
        have n : v ∈ L := mem_filter.mpr ⟨hv,pv⟩
        obtain ⟨i,hi,hi',hne⟩ := dl u m v n different
        exact ⟨i,lside m ▸ mem_insert_of_mem hi,lside n ▸ mem_insert_of_mem hi',hne⟩
      · exact ⟨j,mem_insert_self ..,mem_insert_self ..,fun eq ↦ pv (eq.symm.trans pu)⟩
      · exact ⟨j,mem_insert_self ..,mem_insert_self ..,fun eq ↦ pu (eq.trans pv)⟩
      · have m : u ∈ R := mem_filter.mpr ⟨hu,pu⟩
        have n : v ∈ R := mem_filter.mpr ⟨hv,pv⟩
        obtain ⟨i,hi,hi',hne⟩ := dr u m v n different
        exact ⟨i,rside m ▸ mem_insert_of_mem hi,rside n ▸ mem_insert_of_mem hi',hne⟩
    · have split : (∑ u ∈ L, (S u).card)+(∑ u ∈ R, (S u).card)=∑ u ∈ A, (S u).card :=
        sum_filter_add_sum_filter_not A p _
      have ll := sum_le_sum (s := L) (fun u h ↦ lcost h)
      have rr := sum_le_sum (s := R) (fun u h ↦ rcost h)
      simp only [sum_add_distrib,sum_const,nsmul_one] at ll rr
      have growth : 1 ≤ L.card*R.card := Nat.mul_pos lp rp
      have slack : L.card+R.card ≤ L.card*R.card+1 := by
        nlinarith [Nat.sub_add_cancel (show 1 ≤ L.card by omega),
          Nat.sub_add_cancel (show 1 ≤ R.card by omega),
          (Nat.zero_le ((L.card-1)*(R.card-1)))]
      have lb : 2 ≤ L.card*(L.card+1) := by nlinarith
      have rb : 2 ≤ R.card*(R.card+1) := by nlinarith
      have ab : 2 ≤ A.card*(A.card+1) := by nlinarith
      have lt' := Nat.sub_add_cancel lb
      have rt' := Nat.sub_add_cancel rb
      have at' := Nat.sub_add_cancel ab
      rw [← al] at at' ⊢
      nlinarith

end WeightedChains.DThree.ExchangeMajority
