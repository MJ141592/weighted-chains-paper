import Mathlib

/-! Finite sumset estimates for the periods of four-letter digit images. -/
namespace WeightedChains.AdditiveFibres
open Finset
open scoped Pointwise
noncomputable section
variable {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq ι]
def periods (S : Finset G) : Finset G := univ.filter fun a ↦ ∀ x ∈ S, x+a∈S

private theorem per {s : Finset G} {a : G} : a ∈ periods s ↔ ∀ x ∈ s, x+a∈s := by
  classical simp [periods]
private theorem per0 (s : Finset G) : 0 ∈ periods s := per.mpr (by simp)
private theorem perneg {S : Finset G} {a : G} (ha : a ∈ periods S) : -a ∈ periods S := by
  classical
  have e : S.image (·+a) = S := eq_of_subset_of_card_le
    (by intro x hx; obtain ⟨v,hv,rfl⟩ := mem_image.mp hx; exact per.mp ha _ hv)
    (by rw [card_image_of_injective _ (add_left_injective _)])
  apply per.mpr; intro x hx
  obtain ⟨y,hy,eq⟩ := mem_image.mp (e ▸ hx)
  rw [← eq]; simpa [add_assoc] using hy
private theorem peradd {S : Finset G} {a b : G} (ha : a ∈ periods S) (hb : b ∈ periods S) :
    a+b ∈ periods S := per.mpr fun x hx ↦ by rw [← add_assoc]; exact per.mp hb _ (per.mp ha _ hx)
private theorem inherit (S A : Finset G) : periods S ⊆ periods (S+A) := by
  intro a ha; apply per.mpr; intro x hx
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨_,per.mp ha _ hs,_,ht,by abel⟩
omit [Fintype G] in
private theorem included (S : Finset G) {A : Finset G} (ha : 0 ∈ A) : S ⊆ S+A :=
  fun _ hs ↦ mem_add.mpr ⟨_,hs,0,ha,add_zero _⟩

private theorem growth {H S T : Finset G} (sub : S ⊆ T) (ne : S ≠ T)
    (hs : H ⊆ periods S) (ht : H ⊆ periods T)
    (inv : ∀ h ∈ H, -h ∈ H) : S.card + H.card ≤ T.card := by
  classical
  obtain ⟨g,hgt,hgs⟩ : ∃ g ∈ T, g ∉ S := by
    by_contra! h; exact ne (Subset.antisymm sub h)
  have h : H.image (g+·) ⊆ T\S := by
    intro y hy; obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    refine mem_sdiff.mpr ⟨per.mp (ht ha) _ hgt, ?_⟩
    intro h; exact hgs (by simpa [add_assoc] using per.mp (hs (inv _ ha)) _ h)
  have hc := card_le_card h
  rw [card_image_of_injective _ (add_right_injective _),card_sdiff_of_subset sub] at hc
  have := card_le_card sub; omega

private theorem per_growth {S A : Finset G} (ha : 0 ∈ A) (ne : S ≠ S+A) :
    S.card+(periods S).card ≤ (S+A).card :=
  growth (included _ ha) ne (fun _ h ↦ h) (inherit _ _) (fun _ h ↦ perneg h)

/-- A one-point increase by at least three digits produces a periodic sumset. -/
private theorem one_growth {S A : Finset G} (ha : 0 ∈ A) (size : 3 ≤ A.card)
    (step : (S+A).card = S.card+1) : A ⊆ periods (S+A) := by
  classical
  have inc := included S ha
  have hc : ((S+A)\S).card = 1 := by rw [card_sdiff_of_subset inc,step]; omega
  obtain ⟨g,hg⟩ := card_eq_one.mp hc
  have memg := mem_sdiff.mp (hg ▸ mem_singleton_self g)
  have unique (v : G) (hv : v ∈ S+A) (hn : v ≠ g) : v ∈ S := by
    by_contra h
    have := mem_sdiff.mpr ⟨hv,h⟩; rw [hg,mem_singleton] at this; exact hn this
  have predecessor (a : G) (aa : a ∈ A) (an : a ≠ 0) : g-a ∈ S := by
    have notper : a ∉ periods S := by
      intro h
      have two : ({0,a} : Finset G) ⊆ periods S := insert_subset (per0 S) (singleton_subset_iff.mpr h)
      have hn := card_le_card two
      simp [Ne.symm an] at hn
      have bound := per_growth ha (fun e ↦ by rw [← e] at step; omega)
      omega
    obtain ⟨y,hy,hn⟩ : ∃ y ∈ S, y+a ∉ S := by simpa [per] using notper
    have eq : y+a=g := by by_contra h; exact hn (unique _ (mem_add.mpr ⟨_,hy,_,aa,rfl⟩) h)
    simpa [← eq] using hy
  intro a aa; by_cases an : a=0
  · simpa [an] using per0 (S+A)
  apply per.mpr; intro x hx
  by_cases xg : x=g
  · subst x
    have many : 1 < (A.erase 0).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨b,bh,ba⟩ := exists_mem_ne many a
    obtain ⟨bn,bb⟩ := mem_erase.mp bh
    have h' : g-b+a∈S := unique _ (mem_add.mpr ⟨_,predecessor b bb bn,_,aa,rfl⟩) (by
      intro eq; apply ba; apply sub_eq_zero.mp; calc b-a = g-(g-b+a) := by abel
                                                  _ = 0 := by rw [eq,sub_self])
    exact mem_add.mpr ⟨_,h',_,bb,by abel⟩
  · exact mem_add.mpr ⟨_,unique _ hx xg,_,aa,rfl⟩

/-- A minimal growing reserve of four-letter images inside a group of order
h uses at most (h-1)/2 coordinates. The second invariant records the spare
point after the first increase, until the first period appears. -/
private theorem strong_reserve (A : ι → Finset G) (J : Finset ι)
    (zero : ∀ i, 0∈A i) (four : ∀ i, 4≤(A i).card) :
    ∃ T ⊆ J, 2*T.card+1 ≤ (∑ i ∈ T,A i).card ∧
      ∀ j ∈ J\T, A j ⊆ periods (∑ i ∈ T,A i) := by
  classical
  let U (T : Finset ι) := ∑ i ∈ T, A i
  let P (T : Finset ι) := 2*T.card+1 ≤ (U T).card ∧
      (T.Nonempty → (periods (U T)).card=1 → 2*T.card+2 ≤ (U T).card)
  let D := J.powerset.filter P
  have empty : ∅ ∈ D := by simp [D,P,U]
  obtain ⟨T,ht,maxT⟩ := exists_max_image D card ⟨_,empty⟩
  obtain ⟨inJ,main,extra⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp inJ,main,?_⟩
  intro j hj
  obtain ⟨jJ,jT⟩ := mem_sdiff.mp hj
  by_contra h
  have ne : U T ≠ U T+A j := by
    intro e; apply h; intro a ha; apply per.mpr; intro x hx
    change x+a ∈ U T; rw [e]; exact mem_add.mpr ⟨_,hx,_,ha,rfl⟩
  have low := per_growth (zero j) ne
  have pp := card_pos.mpr ⟨_,per0 (U T)⟩
  have lt := card_lt_card (ssubset_of_subset_of_ne (included _ (zero j)) ne)
  have transition := one_growth (S:=U T) (A:=A j) (zero j) (by have :=four j;omega)
  have newcard := four j
  have innew : insert j T ∈ D := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset jJ (mem_powerset.mp inJ)),?_⟩
    dsimp only [P]; rw [card_insert_of_notMem jT]
    have sumnew : U (insert j T)=U T+A j := by simp [U,jT,add_comm]
    rw [sumnew]
    rcases T.eq_empty_or_nonempty with eq | non
    · subst T; simp [U] at *; omega
    · constructor
      · by_cases cp : (periods (U T)).card=1
        · have := extra non cp; omega
        · omega
      · intro _ cp
        have old := card_le_card (inherit (U T) (A j))
        have slack := extra non (by omega)
        by_contra bad
        have hsmall : (U T+A j).card=(U T).card+1 := by omega
        have := card_le_card (transition hsmall)
        omega
  have wrong := maxT _ innew; rw [card_insert_of_notMem jT] at wrong; omega

private theorem weak_reserve (A : ι → Finset G) (J : Finset ι)
    (zero : ∀ i, 0∈A i) :
    ∃ T ⊆ J, T.card < (∑ i ∈ T,A i).card ∧
      ∀ j ∈ J\T, A j ⊆ periods (∑ i ∈ T,A i) := by
  classical
  let U (T : Finset ι) := ∑ i ∈ T,A i
  let D := J.powerset.filter fun T ↦ T.card < (U T).card
  have empty : ∅ ∈ D := by simp [D,U]
  obtain ⟨T,ht,maxT⟩ := exists_max_image D card ⟨_,empty⟩
  obtain ⟨inJ,main⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp inJ,main,?_⟩
  intro j hj
  obtain ⟨jJ,jT⟩ := mem_sdiff.mp hj
  by_contra h
  have ne : U T ≠ U T+A j := by
    intro e; apply h; intro a ha; apply per.mpr; intro x hx
    change x+a∈U T; rw [e]; exact mem_add.mpr ⟨_,hx,_,ha,rfl⟩
  have lt := card_lt_card (ssubset_of_subset_of_ne (included _ (zero j)) ne)
  have newmem : insert j T ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset jJ (mem_powerset.mp inJ)),?_⟩
    rw [card_insert_of_notMem jT, show U (insert j T)=U T+A j by simp [U,jT,add_comm]]
    omega
  have bad := maxT _ newmem; rw [card_insert_of_notMem jT] at bad; omega

omit [Fintype G] in
private theorem sum_zero_mem (A : ι → Finset G) (z : ∀ i, 0 ∈ A i) (J : Finset ι) :
    0∈∑ i∈J,A i := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih => rw [sum_insert hi]; exact mem_add.mpr ⟨_,z i,_,ih,zero_add _⟩

private theorem quotient_count (A : ι → Finset G) (z : ∀ i, 0∈A i) (J : Finset ι)
    (bad : ∑ i ∈ J,A i ≠ univ) :
    let H := periods (∑ i ∈ J,A i)
    (J.filter (fun i ↦ ¬A i ⊆ H)).card*H.card+2*H.card ≤ Fintype.card G := by
  classical
  let S (T : Finset ι) := ∑ i∈T,A i
  let H := periods (S J)
  let O := J.filter (fun i ↦ ¬ A i ⊆ H)
  let P (T : Finset ι) := H+S T
  have HH : H ⊆ periods H := fun _ ha ↦ per.mpr (fun _ hx ↦ peradd hx ha)
  have HP (T : Finset ι) : H ⊆ periods (P T) := HH.trans (inherit H (S T))
  have inv : ∀ a∈H, -a∈H := fun _ ha ↦ perneg ha
  have final : P J = S J := by
    apply Subset.antisymm
    · intro x hx; obtain ⟨a,ha,s,hs,rfl⟩ := mem_add.mp hx; simpa [add_comm] using per.mp ha _ hs
    · exact fun _ hx ↦ mem_add.mpr ⟨_,per0 _,_,hx,zero_add _⟩
  have decomposition {T : Finset ι} (sub : T⊆J) : P T + S (J\T) = S J := by
    rw [← final]; dsimp [P,S]; rw [add_assoc,add_comm (∑ i∈T,A i),sum_sdiff sub]
  have count (T : Finset ι) (bnd : T⊆O) : T.card*H.card+H.card ≤ (P T).card := by
    induction T using Finset.induction_on with
    | empty => simp [P,S]
    | insert j T hi ih =>
      have js := bnd (mem_insert_self ..)
      obtain ⟨jj,jh⟩ := mem_filter.mp js
      have hbnd : T ⊆ O := (subset_insert _ _).trans bnd
      have tj : T ⊆ J := hbnd.trans (filter_subset ..)
      have e : P (insert j T) = P T + A j := by simp [P,S,hi,add_assoc,add_comm]
      have ne : P T ≠ P T+A j := by
        intro ev
        apply jh; intro a ha
        have hin : a ∈ periods (P T) := per.mpr (fun v hv ↦ ev ▸ mem_add.mpr ⟨_,hv,_,ha,rfl⟩)
        have := inherit (P T) (S (J\T)) hin
        rwa [decomposition tj] at this
      have gain := growth (included _ (z j)) ne (HP T) ((HP T).trans (inherit _ _)) inv
      have old := ih hbnd
      rw [card_insert_of_notMem hi,Nat.add_mul,e]; omega
  have old := count O (by rfl)
  have sub : P O ⊆ S J := by
    rw [← decomposition (filter_subset .. : O⊆J)]
    exact included _ (sum_zero_mem A z _)
  have upper : (S J).card+H.card ≤ Fintype.card G := by
    simpa only [card_univ] using growth (subset_univ (S J)) bad (show H ⊆ periods (S J) from fun _ h ↦ h)
      (show H ⊆ periods (univ : Finset G) from fun _ _ ↦ per.mpr (by simp)) inv
  change O.card*H.card+2*H.card ≤ _
  have := card_le_card sub
  omega

omit [Fintype G] in
private theorem sum_in_period {A : ι → Finset G} {J T : Finset ι} (H : Finset G)
    (zero : 0∈H) (closed : ∀ a∈H, ∀ b∈H, a+b∈H)
    (sub : T ⊆ J) (inH : ∀ i∈J, A i⊆H) : (∑ i∈T,A i)⊆H := by
  induction T using Finset.induction_on with
  | empty => simpa using zero
  | insert i T hi ih =>
    rw [sum_insert hi]; intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    exact closed _ (inH _ (sub (mem_insert_self ..)) ha) _ (ih ((subset_insert ..).trans sub) hb)

private theorem inner_bound (A : ι → Finset G) (k : ℕ) (H : Finset G)
    (W : Finset ι) (within : ∀ i∈W, A i ⊆ H) (hbad : H ≠ univ)
    (h0 : 0 ∈ H) (hadd : ∀ a∈H, ∀ b∈H, a+b∈H)
    (rescue : ∀ R T : Finset ι, Disjoint R T → R.card = k →
      (∀ i∈R, A i ⊆ periods (∑ j∈T,A j)) → ∑ j∈T,A j = univ)
    (q : ℕ) (reserve : ∃ T ⊆ W, q*T.card+1 ≤ (∑ i∈T,A i).card ∧
      ∀ j∈W\T, A j ⊆ periods (∑ i∈T,A i)) : q*W.card+q+1 ≤ q*k+H.card := by
  classical
  obtain ⟨T,tw,sz,stable⟩ := reserve
  have inH := sum_in_period H h0 hadd tw within
  have ub := card_le_card inH
  have few : (W\T).card < k := by
    by_contra! many
    obtain ⟨R,rr,cr⟩ := exists_subset_card_eq many
    have dis := disjoint_left.mpr fun i (hi : i∈R) ht ↦ (mem_sdiff.mp (rr hi)).2 ht
    have ex := rescue R T dis cr (fun i hi ↦ stable i (rr hi))
    rw [ex] at inH; exact hbad (Subset.antisymm (subset_univ _) inH)
  rw [card_sdiff_of_subset tw] at few
  have small : W.card+1 ≤ k+T.card := by have := card_le_card tw; omega
  have := Nat.mul_le_mul_left q small
  simp only [Nat.mul_add,Nat.mul_one] at this; omega

/-- A proper sumset omitting a single coordinate would leave too few
coordinates to contain a full k-path stabilized by its periods. -/
theorem single_complement_full {n k : ℕ} (A : Fin n → Finset G)
    (z : ∀ i, 0∈A i) (two : ∀ i, 2 ≤ (A i).card) (size : Fintype.card G=3*k+1)
    (hn : 3*k+1≤n) (i : Fin n)
    (rescue : ∀ R T : Finset (Fin n), Disjoint R T → R.card = k →
      (∀ j∈R, A j ⊆ periods (∑ t∈T,A t)) → ∑ t∈T,A t = univ) :
    ∑ j ∈ (univ.erase i), A j = univ := by
  classical
  let J := univ.erase i
  let H := periods (∑ j∈J,A j)
  let O := J.filter fun j ↦ ¬A j⊆H
  let W := J.filter fun j ↦ A j⊆H
  by_contra bad
  have out := quotient_count A z J bad
  change O.card*H.card +2*H.card ≤ _ at out
  rw [size] at out
  have full : O.card+W.card=J.card := by simpa only [O,W,add_comm] using card_filter_add_card_filter_not (s:=J) (fun j ↦ A j⊆H)
  have cJ : J.card+1=n := by simp [J,card_erase_of_mem]; omega
  have hp := card_pos.mpr ⟨_,per0 (∑ j∈J,A j)⟩
  change 0<H.card at hp
  have hbad : H≠univ := by intro e; rw [e,card_univ,size] at out; omega
  have contained : ∀ j∈W, A j ⊆ H := fun _ hj ↦ (mem_filter.mp hj).2
  have allin := inner_bound A k H W contained hbad (per0 _) (fun _ ha _ hb ↦ peradd ha hb) rescue 1 (by
    obtain ⟨T,h,c,s⟩ := weak_reserve A W z; exact ⟨T,h,by omega,s⟩)
  by_cases little : H.card=1
  · have empty : W=∅ := eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have := card_le_card (contained j hj); have := two j; omega
    rw [empty,card_empty] at full; rw [little,Nat.mul_one] at out; omega
  · have hh : 2≤H.card := by omega
    have double := Nat.mul_le_mul_left O.card hh
    nlinarith

/-- Four-element digit images suffice to cover the group after removing
any k coordinates. -/
theorem four_complement_full {n k : ℕ} (A : Fin n → Finset G) (z : ∀ i, 0∈A i)
    (four : ∀ i, 4≤(A i).card) (size : Fintype.card G=3*k+1)
    (hn : 3*k+1≤n) (I : Finset (Fin n)) (ci : I.card ≤ k)
    (rescue : ∀ R T : Finset (Fin n), Disjoint R T → R.card = k →
      (∀ j∈R, A j ⊆ periods (∑ t∈T,A t)) → ∑ t∈T,A t = univ) :
    ∑ j ∈ Iᶜ,A j = univ := by
  classical
  let J := Iᶜ
  let H := periods (∑ j∈J,A j)
  let O := J.filter fun j ↦ ¬A j⊆H
  let W := J.filter fun j ↦ A j⊆H
  by_contra bad
  have out := quotient_count A z J bad
  change O.card*H.card +2*H.card ≤ _ at out
  rw [size] at out
  have full : O.card+W.card=J.card := by simpa only [O,W,add_comm] using card_filter_add_card_filter_not (s:=J) (fun j ↦ A j⊆H)
  have cJ : J.card+I.card=n := by simp [J,card_compl,Nat.sub_add_cancel (show I.card ≤ n by simpa using card_le_univ I)]
  have hp := card_pos.mpr ⟨_,per0 (∑ j∈J,A j)⟩
  change 0<H.card at hp
  have hbad : H≠univ := by intro e; rw [e,card_univ,size] at out; omega
  have contained : ∀ j∈W, A j ⊆ H := fun _ hj ↦ (mem_filter.mp hj).2
  by_cases little : H.card<4
  · obtain ⟨T,sub,sz,stable⟩ := strong_reserve A J z four
    have complete : T=J := by
      apply Subset.antisymm sub; intro j hj; by_contra jt
      have ah := stable j (mem_sdiff.mpr ⟨hj,jt⟩)
      have persist := inherit (∑ i∈T,A i) (∑ i∈J\T,A i)
      rw [add_comm,sum_sdiff sub] at persist
      have bnd := card_le_card (ah.trans persist)
      have := four j; change (A j).card ≤ H.card at bnd; omega
    rw [complete] at sz
    have cap := card_le_univ (∑ j∈J,A j); rw [size] at cap; omega
  · have allin := inner_bound A k H W contained hbad (per0 _) (fun _ ha _ hb ↦ peradd ha hb) rescue 2 (strong_reserve A W z four)
    have quadruple := Nat.mul_le_mul_left O.card (show 4≤H.card by omega)
    nlinarith

end
end WeightedChains.AdditiveFibres
