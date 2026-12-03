import WeightedChains.DThree.GapCapacity
import WeightedChains.DThree.AdditivePeriods
import WeightedChains.DThree.Eventual.Main

/-! Additive colourings of products of chains. A single separated fibre forces a
supply of complementary coordinates realizing every colour. -/
namespace WeightedChains.AdditiveFibres
open Finset WeightedChains.Cube
noncomputable section

variable {n d k : ℕ}
abbrev Colour (d k : ℕ) := ZMod (d*k+1)
def score (f : Fin n → Fin (d+1) → Colour d k) (x : Cube n d) := ∑ i, f i (x i)

private def vals (f : Fin n → Fin (d+1) → Colour d k) (T : Finset (Fin n)) :
    Finset (Colour d k) := univ.image fun x : Cube n d ↦ ∑ i ∈ T, f i (x i)

private theorem mem_vals {f : Fin n → Fin (d+1) → Colour d k} {T : Finset (Fin n)} {v} :
    v ∈ vals f T ↔ ∃ x : Cube n d, ∑ i ∈ T, f i (x i) = v := by classical simp [vals]

private theorem enlarge {f : Fin n → Fin (d+1) → Colour d k} {T : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ T) (a : Fin (d+1)) (v : Colour d k) (hv : v ∈ vals f T) :
    v+f i a ∈ vals f (insert i T) := by
  classical
  obtain ⟨x,rfl⟩ := mem_vals.mp hv
  apply mem_vals.mpr
  refine ⟨Function.update x i a, ?_⟩
  rw [sum_insert hi, Function.update_self, add_comm]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (show j ≠ i from fun h ↦ hi (h ▸ hj))]

private theorem stable_reserve (f : Fin n → Fin (d+1) → Colour d k)
    (b : Cube n d) (hb : ∀ i, f i (b i) = 0) (I : Finset (Fin n)) :
    ∃ T : Finset (Fin n), T ⊆ Iᶜ ∧ T.card < (vals f T).card ∧
      ∀ i ∉ I, i ∉ T → ∀ a, ∀ v ∈ vals f T, v + f i a ∈ vals f T := by
  classical
  let D := Iᶜ.powerset.filter fun T ↦ T.card < (vals f T).card
  have hd : ∅ ∈ D := by
    have : (0 : Colour d k) ∈ vals f (∅ : Finset (Fin n)) := mem_vals.mpr ⟨b,by simp⟩
    simp [D, card_pos.mpr ⟨_,this⟩]
  obtain ⟨T,hT,hmax⟩ := exists_max_image D card ⟨_,hd⟩
  have h := (mem_filter.mp hT)
  refine ⟨T, mem_powerset.mp h.1, h.2, ?_⟩
  intro i hi hit a v hv
  have sub : vals f T ⊆ vals f (insert i T) := fun z hz ↦ by
    simpa [hb] using enlarge hit (b i) z hz
  suffices eq : vals f T = vals f (insert i T) by rw [eq]; exact enlarge hit a v hv
  by_contra he
  have lt := card_lt_card (ssubset_of_subset_of_ne sub he)
  have hmem : insert i T ∈ D := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset (mem_compl.mpr hi) (mem_powerset.mp h.1)), ?_⟩
    rw [card_insert_of_notMem hit]; omega
  have hn := hmax _ hmem
  rw [card_insert_of_notMem hit] at hn
  omega

/-- A saturated path throughout any coordinate interval. -/
private theorem chain_between (a b : Cube n d) (ab : a ≤ b) :
    ∃ P : Finset (Cube n d), (∀ x ∈ P, a ≤ x ∧ x ≤ b) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≤ y ∨ y ≤ x) ∧ P.card = rank b + 1 - rank a := by
  classical
  generalize he : rank b - rank a = e
  induction e generalizing a with
  | zero =>
    have eq : a = b := by by_contra h; have := rank_strictMono ab h; omega
    subst a; exact ⟨{b},by simp,by simp,by simp⟩
  | succ e ih =>
    obtain ⟨v,av,vb,rv⟩ := DThree.exists_at_offset ab 1 (by omega)
    obtain ⟨P,bd,ch,sz⟩ := ih v vb (by omega)
    have out : a ∉ P := by
      intro ha
      have := rank_mono (bd a ha).1
      omega
    refine ⟨insert a P, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl,ab⟩
      · exact ⟨av.trans (bd x hx).1,(bd x hx).2⟩
    · intro x hx y hy
      rcases mem_insert.mp hx with ex | hx
      · subst x; rcases mem_insert.mp hy with ey | hy
        · exact Or.inl ey.ge
        · exact Or.inl (av.trans (bd _ hy).1)
      · rcases mem_insert.mp hy with ey | hy
        · subst y; exact Or.inr (av.trans (bd _ hx).1)
        · exact ch _ hx _ hy
    · rw [card_insert_of_notMem out, sz]; have := rank_mono vb; omega

private def paint (b : Cube n d) (T : Finset (Fin n)) (a : Fin (d+1)) : Cube n d :=
  fun i ↦ if i ∈ T then a else b i

private theorem rank_span (b : Cube n d) (T : Finset (Fin n)) :
    rank (paint b T ⊤) = rank (paint b T ⊥) + d*T.card := by
  classical
  have h (i : Fin n) : ((paint b T ⊤ i : Fin (d+1)) : ℕ) =
      (paint b T ⊥ i : ℕ) + if i ∈ T then d else 0 := by by_cases hi : i ∈ T <;> simp [paint,hi,bot_eq_zero]
  simp [rank,h,sum_add_distrib,Nat.mul_comm]

private theorem mask {b : Cube n d} {T : Finset (Fin n)} {x : Cube n d}
    (hx : paint b T ⊥ ≤ x ∧ x ≤ paint b T ⊤) (i : Fin n) (hi : i ∉ T) : x i = b i := by
  exact le_antisymm (by simpa [paint,hi] using hx.2 i) (by simpa [paint,hi] using hx.1 i)

private def patch (T : Finset (Fin n)) (x w : Cube n d) : Cube n d :=
  fun i ↦ if i ∈ T then w i else x i

private theorem score_patch (f : Fin n → Fin (d+1) → Colour d k) (T : Finset (Fin n))
    (x w : Cube n d) :
    score f (patch T x w) = (∑ i ∈ T, f i (w i)) + score f x - ∑ i ∈ T, f i (x i) := by
  classical
  unfold score
  rw [← sum_add_sum_compl T (fun i ↦ f i (patch T x w i)),
    ← sum_add_sum_compl T (fun i ↦ f i (x i))]
  have h₁ : ∑ i ∈ T, f i (patch T x w i) = ∑ i ∈ T, f i (w i) :=
    sum_congr rfl fun i hi ↦ by simp [patch,hi]
  have h₂ : ∑ i ∈ Tᶜ, f i (patch T x w i) = ∑ i ∈ Tᶜ, f i (x i) :=
    sum_congr rfl fun i hi ↦ by simp [patch,mem_compl.mp hi]
  rw [h₁,h₂]; abel

private theorem collision {f : Fin n → Fin (d+1) → Colour d k} {b : Cube n d}
    (hb : ∀ i, f i (b i) = 0) (sep : KSeparated {x | score f x = 0} k)
    {R T : Finset (Fin n)} (dis : Disjoint R T) (size : R.card ≤ k)
    {x y : Cube n d} (hx : ∀ i ∉ R, x i = b i) (hy : ∀ i ∉ R, y i = b i)
    (xy : x ≤ y) (same : score f x = score f y) (hm : -score f x ∈ vals f T) : x=y := by
  classical
  obtain ⟨w, hw⟩ := mem_vals.mp hm
  have agree (i) (hi : i ∈ T) : i ∉ R := fun h ↦ disjoint_left.mp dis h hi
  have ax : ∑ i ∈ T, f i (x i) = 0 := sum_eq_zero fun i hi ↦ by rw [hx _ (agree _ hi),hb]
  have ay : ∑ i ∈ T, f i (y i) = 0 := sum_eq_zero fun i hi ↦ by rw [hy _ (agree _ hi),hb]
  have mx : score f (patch T x w) = 0 := by rw [score_patch,hw,ax]; abel
  have my : score f (patch T y w) = 0 := by rw [score_patch,hw,ay,← same]; abel
  have le : patch T x w ≤ patch T y w := fun i ↦ by by_cases hi : i ∈ T <;> simp [patch,hi,xy i]
  have hd : differingCoordinates (patch T x w) (patch T y w) ⊆ R := by
    intro i hi
    by_contra h
    have := (mem_filter.mp hi).2
    by_cases e : i ∈ T <;> simp_all [patch,hx i h,hy i h]
  have eq : patch T x w = patch T y w := by
    by_contra ne
    exact (not_lt_of_ge ((card_le_card hd).trans size)) (sep mx my le ne)
  funext i
  by_cases hi : i ∈ T
  · exact (hx _ (agree _ hi)).trans (hy _ (agree _ hi)).symm
  · simpa [patch,hi] using congrFun eq i

private theorem full_of_stable {f : Fin n → Fin (d+1) → Colour d k} {b : Cube n d}
    (hb : ∀ i, f i (b i) = 0) (sep : KSeparated {x | score f x = 0} k)
    {R T : Finset (Fin n)} (dr : Disjoint R T) (cr : R.card=k)
    (stable : ∀ i∈R, ∀ a, ∀ v∈vals f T, v+f i a ∈ vals f T) : vals f T=univ := by
  classical
  have lo : paint b R ⊥ ≤ paint b R ⊤ := fun i ↦ by by_cases e : i ∈ R <;> simp [paint,e]
  obtain ⟨P,bd,ch,sz⟩ := chain_between _ _ lo
  have ssz : P.card = d*k+1 := by rw [sz,rank_span,cr]; omega
  have zero : (0 : Colour d k) ∈ vals f T := mem_vals.mpr ⟨b,by simp [hb]⟩
  have shift (x) (xp : x ∈ P) (z) (hz : z ∈ vals f T) : z + score f x ∈ vals f T := by
    have aux (U : Finset (Fin n)) (v) (hv : v ∈ vals f T) : v + ∑ i ∈ U, f i (x i) ∈ vals f T := by
      induction U using Finset.induction_on generalizing v with
      | empty => simpa using hv
      | @insert i U hi ih =>
        rw [sum_insert hi, ← add_assoc]
        apply ih
        by_cases ir : i ∈ R
        · exact stable i ir _ _ hv
        · simpa [mask (bd _ xp) i ir,hb] using hv
    exact aux univ z hz
  have neg (x) (xp : x ∈ P) : -score f x ∈ vals f T := by
    have eq : (vals f T).image (· + score f x) = vals f T :=
      eq_of_subset_of_card_le (by
        intro z hz; obtain ⟨v,hv,rfl⟩ := mem_image.mp hz; exact shift x xp v hv)
        (by rw [card_image_of_injective _ (add_left_injective _)])
    obtain ⟨z,hz,he⟩ := mem_image.mp (eq ▸ zero)
    rwa [eq_neg_of_add_eq_zero_left he] at hz
  have inj : Set.InjOn (score f) (P : Set (Cube n d)) := by
    intro x hx y hy he
    rcases ch x hx y hy with le | le
    · exact collision hb sep dr cr.le (mask (bd _ hx)) (mask (bd _ hy)) le he (neg _ hx)
    · exact (collision hb sep dr cr.le (mask (bd _ hy)) (mask (bd _ hx)) le he.symm (neg _ hy)).symm
  have sub : P.image (score f) ⊆ vals f T := by
    intro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; simpa using shift x hx 0 zero
  have hcard := card_le_card sub
  rw [card_image_of_injOn inj,ssz] at hcard
  exact eq_univ_of_card _ (by simpa [ZMod.card] using le_antisymm (by simpa [ZMod.card] using card_le_univ (vals f T)) hcard)
private theorem reserve_full {f : Fin n → Fin (d+1) → Colour d k} {b : Cube n d}
    (hb : ∀ i, f i (b i) = 0) (sep : KSeparated {x | score f x = 0} k)
    (hn : d*k + 2*k ≤ n) (I : Finset (Fin n)) (ci : I.card ≤ k) :
    ∃ T : Finset (Fin n), T ⊆ Iᶜ ∧ vals f T = univ := by
  classical
  obtain ⟨T,ht,ct,stable⟩ := stable_reserve f b hb I
  have ct' : (vals f T).card ≤ d*k+1 := by simpa [ZMod.card] using card_le_univ (vals f T)
  have hrem : k ≤ (I ∪ T)ᶜ.card := by
    rw [card_compl]; have hu := card_union_le I T; simp only [Fintype.card_fin]; omega
  obtain ⟨R,hr,cr⟩ := exists_subset_card_eq hrem
  have dr : Disjoint R T := disjoint_left.mpr fun i hi h ↦ mem_compl.mp (hr hi) (mem_union_right _ h)
  refine ⟨T,ht,full_of_stable hb sep dr cr ?_⟩
  intro i ir
  have h := mem_compl.mp (hr ir)
  exact stable i (fun e ↦ h (mem_union_left _ e)) (fun e ↦ h (mem_union_right _ e))

private theorem middle_colour {l v x y z h : Cube n d} {G : Cube n d → Colour d k}
    (span : rank h = rank l + d*k)
    (lv : l ≤ v) (vx : v ≤ x) (vy : v ≤ y) (xz : x ≤ z) (yz : y ≤ z) (zh : z ≤ h)
    (rx : rank x = rank v+1) (ry : rank y = rank v+1) (rz : rank z = rank v+2)
    (proper : ∀ a b : Cube n d, l ≤ a → a ≤ b → b ≤ h → G a = G b → a=b) : G x = G y := by
  classical
  obtain ⟨P,bp,cp,np⟩ := chain_between l v lv
  obtain ⟨Q,bq,cq,nq⟩ := chain_between z h zh
  have sepPQ (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : a ≠ b := by
    intro eq
    have := rank_mono (bp a ha).2
    have := rank_mono (bq b hb).1
    subst b; omega
  have dis : Disjoint P Q := disjoint_left.mpr fun a ha hb ↦ sepPQ a ha a hb rfl
  let C := P ∪ Q
  have size : C.card = d*k := by
    dsimp [C]; rw [card_union_of_disjoint dis,np,nq]; have := rank_mono lv; have := rank_mono zh; omega
  have bd (a) (ha : a ∈ C) : l ≤ a ∧ a ≤ h := by
    rcases mem_union.mp ha with ha|ha
    · exact ⟨(bp a ha).1,(bp a ha).2.trans (vx.trans (xz.trans zh))⟩
    · exact ⟨lv.trans (vx.trans (xz.trans (bq a ha).1)),(bq a ha).2⟩
  have ord (a) (ha : a ∈ C) (b) (hb : b ∈ C) : a ≤ b ∨ b ≤ a := by
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact cp a ha b hb
    · exact Or.inl ((bp a ha).2.trans (vx.trans (xz.trans (bq b hb).1)))
    · exact Or.inr ((bp b hb).2.trans (vx.trans (xz.trans (bq a ha).1)))
    · exact cq a ha b hb
  have inj : Set.InjOn G (C : Set (Cube n d)) := by
    intro a ha b hb eq
    rcases ord a ha b hb with le|le
    · exact proper _ _ (bd _ ha).1 le (bd _ hb).2 eq
    · exact (proper _ _ (bd _ hb).1 le (bd _ ha).2 eq.symm).symm
  have gap (a : Cube n d) (va : v ≤ a) (az : a ≤ z) (ra : rank a = rank v+1) :
      G a ∉ C.image G := by
    intro ha; obtain ⟨w,hw,eq⟩ := mem_image.mp ha
    rcases mem_union.mp hw with hp|hq
    · have e := proper w a (bp w hp).1 ((bp w hp).2.trans va) (az.trans zh) eq
      have := rank_mono (bp w hp).2; subst w; omega
    · have e := proper a w (lv.trans va) (az.trans (bq w hq).1) (bq w hq).2 eq.symm
      have := rank_mono (bq w hq).1; subst w; omega
  have one : (C.image G)ᶜ.card = 1 := by rw [card_compl, card_image_of_injOn inj,size,ZMod.card]; omega
  exact (card_le_one.mp one.le) _ (mem_compl.mpr (gap _ vx xz rx)) _ (mem_compl.mpr (gap _ vy yz ry))

private theorem update_score {G : Type*} [AddCommGroup G] (f : Fin n → Fin (d+1) → G)
    (x : Cube n d) (i : Fin n) (a : Fin (d+1)) :
    ∑ j, f j (Function.update x i a j) = (∑ j, f j (x j)) - f i (x i) + f i a := by
  classical
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j ↦ f j (x j)) (mem_univ i),
    Function.update_self]
  have eq : ∑ j ∈ univ.erase i, f j (Function.update x i a j) = ∑ j ∈ univ.erase i, f j (x j) :=
    sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [eq]; abel

private theorem step_rank (v : Cube n d) (i : Fin n) (a : Fin (d+1))
    (ha : (a : ℕ) = (v i : ℕ)+1) : rank (Function.update v i a) = rank v+1 := by
  classical
  unfold rank
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j ↦ (v j : ℕ)) (mem_univ i),
    Function.update_self]
  have eq : ∑ j ∈ univ.erase i, (Function.update v i a j : ℕ) = ∑ j ∈ univ.erase i, (v j : ℕ) :=
    sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [eq,ha]; omega

private theorem equal_steps {f : Fin n → Fin (d+1) → Colour d k} {b : Cube n d}
    (hb : ∀ i, f i (b i) = 0) (sep : KSeparated {x | score f x = 0} k)
    (kn : k ≤ n) (hk : 2 ≤ k)
    (fulls : ∀ I : Finset (Fin n), I.card≤k → ∃ T⊆Iᶜ, vals f T=univ)
    {i j : Fin n} (ij : i ≠ j) (a q : Fin d) :
    f i a.succ - f i a.castSucc = f j q.succ - f j q.castSucc := by
  classical
  obtain ⟨R,sub,-,cr⟩ := exists_subsuperset_card_eq (subset_univ ({i,j} : Finset (Fin n)))
    (show ({i,j} : Finset (Fin n)).card ≤ k by simpa [ij] using hk)
    (show k ≤ (univ : Finset (Fin n)).card by simpa using (show k ≤ n by omega))
  have ir : i ∈ R := sub (by simp)
  have jr : j ∈ R := sub (by simp)
  obtain ⟨T,ht,full⟩ := fulls R cr.le
  have dis : Disjoint R T := disjoint_left.mpr fun s hs ht' ↦ mem_compl.mp (ht ht') hs
  let l := paint b R ⊥
  let h := paint b R ⊤
  let v := Function.update (Function.update l i a.castSucc) j q.castSucc
  let x := Function.update v i a.succ
  let y := Function.update v j q.succ
  let z := Function.update x j q.succ
  have vi : v i = a.castSucc := by simp [v,Function.update_of_ne ij]
  have vj : v j = q.castSucc := by simp [v]
  have xi : x i = a.succ := by simp [x]
  have xj : x j = q.castSucc := by simp [x,Function.update_of_ne ij.symm,vj]
  have lv : l ≤ v := by
    intro t; by_cases ei : t=i <;> by_cases ej : t=j <;>
      simp_all [v,l,paint]
  have vx : v ≤ x := by
    intro t; by_cases ei : t=i <;> simp_all [x,Function.update_apply,Fin.le_def]
  have vy : v ≤ y := by
    intro t; by_cases ej : t=j <;> simp_all [y,Fin.le_def]
  have xz : x ≤ z := by
    intro t; by_cases ej : t=j <;> simp_all [z,Fin.le_def]
  have yz : y ≤ z := by
    intro t; by_cases ei : t=i <;> by_cases ej : t=j <;>
      simp_all [x,y,z,Function.update_apply,Fin.le_def]
  have zh : z ≤ h := by
    intro t; by_cases ei : t=i <;> by_cases ej : t=j <;>
      simp_all [z,x,v,l,h,paint,Function.update_apply]
    split <;> simp_all
  have rx : rank x = rank v+1 := step_rank v i _ (by simp [vi])
  have ry : rank y = rank v+1 := step_rank v j _ (by simp [vj])
  have rz : rank z = rank v+2 := by rw [show rank z = rank x+1 from step_rank x j _ (by simp [xj]),rx]
  have e : score f x = score f y := middle_colour (by simpa [h,l,cr] using rank_span b R)
    lv vx vy xz yz zh rx ry rz (fun u w lu uw wh eq ↦
      collision hb sep dis cr.le (mask ⟨lu,uw.trans wh⟩) (mask ⟨lu.trans uw,wh⟩) uw eq
        (by rw [full]; exact mem_univ _))
  change (∑ t, f t (Function.update v i a.succ t)) = ∑ t, f t (Function.update v j q.succ t) at e
  rw [update_score f v i a.succ,update_score f v j q.succ,vi,vj] at e
  linear_combination e

/-- An additive phase of the minimum possible modulus, if nonempty and
separated, is a coordinate-sum residue. This includes arbitrary composite
moduli and arbitrary, coordinate-dependent digit scores. -/
private theorem eq_rank_fibre_of_supplies {f : Fin n → Fin (d+1) → Colour d k} {r : Colour d k}
    (hk : 2 ≤ k) (kn : k≤n)
    (supply : ∀ F : Fin n → Fin (d+1) → Colour d k, ∀ b : Cube n d,
      (∀ i, F i (b i)=0) → KSeparated {x | score F x=0} k →
      ∀ I : Finset (Fin n), I.card≤k → ∃ T⊆Iᶜ, vals F T=univ)
    (b : Cube n d) (br : score f b = r)
    (sep : KSeparated {x | score f x = r} k) :
    ∀ x : Cube n d, score f x = r ↔ rank x ≡ rank b [MOD d*k+1] := by
  classical
  by_cases hd : d = 0
  · subst d; intro x
    have eq : x = b := funext fun i ↦ Fin.ext (by have := (x i).isLt; have := (b i).isLt; omega)
    subst x; exact ⟨fun _ ↦ Nat.ModEq.refl _, fun _ ↦ br⟩
  let F (i : Fin n) (a : Fin (d+1)) := f i a - f i (b i)
  have hF (x : Cube n d) : score F x = score f x-r := by simp [score,F,sum_sub_distrib,← br]
  have F0 (i) : F i (b i) = 0 := sub_self _
  have sp : KSeparated {x | score F x = 0} k := by
    intro x y hx hy le ne
    exact sep (sub_eq_zero.mp ((hF x).symm.trans hx)) (sub_eq_zero.mp ((hF y).symm.trans hy)) le ne
  have fulls := supply F b F0 sp
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  let a₀ : Fin d := ⟨0, by omega⟩
  have ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀,i₁] at this
  let g := F i₀ a₀.succ - F i₀ a₀.castSucc
  have step (i : Fin n) (a : Fin d) : F i a.succ - F i a.castSucc = g := by
    by_cases hi : i = i₀
    · subst i
      exact (equal_steps F0 sp kn hk fulls ne a a₀).trans (equal_steps F0 sp kn hk fulls ne a₀ a₀).symm
    · exact equal_steps F0 sp kn hk fulls hi a a₀
  have digit (i : Fin n) (a : Fin (d+1)) :
      F i a = F i 0 + (a.val : Colour d k)*g := by
    induction a using Fin.induction with
    | zero => simp
    | succ a ih =>
      have hs := step i a
      rw [sub_eq_iff_eq_add] at hs
      rw [hs,ih]
      simp [Nat.cast_add,add_mul]; abel
  have affine (x : Cube n d) :
      score F x = (∑ i, F i 0) + (rank x : Colour d k)*g := by
    unfold score rank
    rw [sum_congr rfl (fun i _ ↦ digit i (x i)),sum_add_distrib, ← sum_mul, Nat.cast_sum]
  obtain ⟨T,-,full⟩ := fulls ∅ (by simp)
  have onto : Function.Surjective (fun z : Colour d k ↦ z*g) := by
    intro y
    obtain ⟨w,hw⟩ := mem_vals.mp (show y + ∑ i ∈ T, F i 0 ∈ vals F T by simp [full])
    refine ⟨∑ i ∈ T, ((w i).val : Colour d k), ?_⟩
    rw [sum_congr rfl (fun i _ ↦ digit i (w i)), sum_add_distrib,← sum_mul] at hw
    linear_combination hw
  have inj := (Finite.injective_iff_surjective).mpr onto
  have anchor : score F b = 0 := by simp [hF,br]
  intro x
  rw [← ZMod.natCast_eq_natCast_iff]
  constructor
  · intro eq
    have he : score F x = score F b := by simp [hF,eq,br]
    rw [affine,affine,add_right_inj] at he
    exact inj he
  · intro eq
    have he : score F x = score F b := by rw [affine,affine,eq]
    rw [anchor,hF] at he
    exact sub_eq_zero.mp he

/-- A nonempty separated additive fibre is a rank residue once `(d+2)*k ≤ n`. -/
theorem eq_rank_fibre {f : Fin n → Fin (d+1) → Colour d k} {r : Colour d k}
    (hk : 2 ≤ k) (hn : (d+2)*k ≤ n) (b : Cube n d) (br : score f b = r)
    (sep : KSeparated {x | score f x = r} k) :
    ∀ x : Cube n d, score f x = r ↔ rank x ≡ rank b [MOD d*k+1] := by
  have hn' : d*k+2*k ≤ n := by simpa [Nat.add_mul] using hn
  exact eq_rank_fibre_of_supplies hk (by omega) (fun _ _ hb sp ↦ reserve_full hb sp hn') b br sep

open scoped Pointwise

/-- The attainable scores on a coordinate set are the finite sumset of
its digit images. -/
private theorem vals_sum (f : Fin n → Fin (d+1) → Colour d k) (T : Finset (Fin n)) :
    vals f T = ∑ i ∈ T, univ.image (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => ext v; simp [mem_vals,eq_comm]
  | insert i T hi ih =>
    rw [sum_insert hi,← ih]; ext v; constructor
    · intro hv; obtain ⟨x,rfl⟩ := mem_vals.mp hv; rw [sum_insert hi]
      exact mem_add.mpr ⟨_,mem_image_of_mem _ (mem_univ _),_,mem_vals.mpr ⟨x,rfl⟩,rfl⟩
    · intro hv; obtain ⟨t,ht,s,hs,rfl⟩ := mem_add.mp hv
      obtain ⟨a,_,rfl⟩ := mem_image.mp ht; simpa [add_comm] using enlarge hi a s hs

private theorem resolve_digit {f : Fin n → Fin 4 → Colour 3 k} {b : Cube n 3}
    (hb : ∀ i, f i (b i)=0) (sep : KSeparated {x | score f x=0} k) (hk : 2≤k)
    (i : Fin n) {a q : Fin 4} (same : f i a=f i q) {T : Finset (Fin n)}
    (out : i∉T) (usable : -f i a ∈ vals f T) : a=q := by
  classical
  let w (t : Fin 4) := Function.update b i t
  have sc (t : Fin 4) : score f (w t) = f i t := by simp [score,w,update_score,hb]
  have m (t : Fin 4) (j : Fin n) (hj : j∉({i} : Finset (Fin n))) : w t j=b j :=
    Function.update_of_ne (by simpa using hj) ..
  have dis : Disjoint ({i} : Finset (Fin n)) T := by simpa
  have ord {s t : Fin 4} (le : s≤t) : w s≤w t := by
    intro j; by_cases h : j=i <;> simp_all [w]
  have eq : w a=w q := by
    rcases le_total a q with le|le
    · exact collision hb sep dis (by simp; omega) (m a) (m q) (ord le)
        (by rwa [sc,sc]) (by rwa [sc])
    · exact (collision hb sep dis (by simp; omega) (m q) (m a) (ord le)
        (by rw [sc,sc,same]) (by rwa [sc,← same])).symm
  simpa [w] using congrFun eq i

private theorem sharp_reserve_full {f : Fin n → Fin 4 → Colour 3 k} {b : Cube n 3}
    (hb : ∀ i, f i (b i) = 0) (sep : KSeparated {x | score f x=0} k)
    (hk : 2≤k) (hn : 3*k+1≤n) (I : Finset (Fin n)) (ci : I.card ≤ k) :
    ∃ T ⊆ Iᶜ, vals f T=univ := by
  classical
  let A (i : Fin n) := univ.image (f i)
  have z (i : Fin n) : 0 ∈ A i := mem_image.mpr ⟨b i,mem_univ _,hb i⟩
  have mem (i : Fin n) (a : Fin 4) : f i a∈A i := mem_image_of_mem _ (mem_univ _)
  have rescue (R T : Finset (Fin n)) (dis : Disjoint R T) (cr : R.card=k)
      (stable : ∀ j ∈ R, A j ⊆ periods (∑ t∈T,A t)) : ∑ t ∈ T, A t=univ := by
    change (∑ t ∈ T,univ.image (f t))=univ; rw [← vals_sum]
    apply full_of_stable hb sep dis cr; intro j hj a v hv
    have p := (mem_filter.mp (stable j hj (mem j a))).2
    rw [vals_sum] at hv ⊢; exact p _ hv
  have size : Fintype.card (Colour 3 k)=3*k+1 := ZMod.card _
  have two (i : Fin n) : 2≤(A i).card := by
    by_contra! h
    have h1 := card_le_one.mp (show (A i).card≤1 by omega)
    have const (a : Fin 4) : f i a=0 := h1 _ (mem i a) _ (z i)
    have eq := resolve_digit hb sep hk i (a:=0) (q:=1) (by simp [const]) (T:=∅) (by simp)
      (by simp [const,mem_vals])
    exact Fin.zero_ne_one eq
  have single (i : Fin n) : vals f (univ.erase i)=univ := by
    rw [vals_sum]; exact single_complement_full A z two size hn i rescue
  have four (i : Fin n) : 4≤(A i).card := by
    have inj : Function.Injective (f i) := fun a q same ↦
      resolve_digit hb sep hk i same (notMem_erase i univ) (by rw [single]; exact mem_univ _)
    simp [A,card_image_of_injective _ inj]
  exact ⟨Iᶜ,Subset.rfl,by rw [vals_sum]; exact four_complement_full A z four size hn I ci rescue⟩

/-- On four letters, `3*k+1` coordinates suffice for every nonempty separated
fibre at modulus `3*k+1` to equal a single rank residue. -/
theorem eq_rank_fibre_four {f : Fin n → Fin 4 → Colour 3 k} {r : Colour 3 k}
    (hk : 2≤k) (hn : 3*k+1≤n) (b : Cube n 3) (br : score f b = r)
    (sep : KSeparated {x | score f x=r} k) :
    ∀ x : Cube n 3, score f x = r ↔ rank x ≡ rank b [MOD 3*k+1] :=
  eq_rank_fibre_of_supplies hk (by omega) (fun _ _ hb sp ↦ sharp_reserve_full hb sp hk hn) b br sep

/-- The sharp size and equality cases for a separated additive fibre.
The empty fibre is included. -/
theorem four_cardinality_and_uniqueness {f : Fin n → Fin 4 → Colour 3 k} {r : Colour 3 k}
    (hk : 2 ≤ k) (hn : 3*k+1 ≤ n) (sep : KSeparated {x | score f x=r} k) :
    let F := univ.filter (fun x : Cube n 3 ↦ score f x = r)
    F.card ≤ (lowerResidueFinset n 3 k).card ∧
      (F.card = (lowerResidueFinset n 3 k).card ↔
        F = lowerResidueFinset n 3 k ∨ F = upperResidueFinset n 3 k) := by
  classical
  let F := univ.filter (fun x : Cube n 3 ↦ score f x = r)
  apply DThree.Eventual.cardinality_and_uniqueness_of_residues hk (by omega) F
  intro maximal
  have positive : F.Nonempty := by
    apply card_pos.mp
    apply lt_of_lt_of_le _ (maximal 0)
    apply card_pos.mpr
    exact ⟨fun _ ↦ 0,by simp [DThree.Eventual.family,DThree.Eventual.phase,rank]⟩
  obtain ⟨b,hb⟩ := positive
  refine ⟨DThree.Eventual.phase k b, ?_⟩
  ext x
  rw [DThree.Eventual.mem_family]
  simp only [F,mem_filter,mem_univ,true_and]
  rw [eq_rank_fibre_four hk hn b (mem_filter.mp hb).2 sep]
  exact (ZMod.natCast_eq_natCast_iff ..).symm

/-- Below `3*k+1`, and with `k<n`, a two-valued digit score has a separated
zero fibre strictly smaller than the rank residue through the zero word. -/
theorem exists_nonrank_fibre_four (kn : k<n) (small : n<3*k+1) :
    ∃ (f : Fin n → Fin 4 → Colour 3 k) (b : Cube n 3),
      score f b=0 ∧ KSeparated {x | score f x=0} k ∧
      ∃ x : Cube n 3, rank x ≡ rank b [MOD 3*k+1] ∧ score f x≠0 := by
  classical
  let f (_ : Fin n) (a : Fin 4) : Colour 3 k := if a≠0 then 1 else 0
  let b : Cube n 3 := fun _ ↦ 0
  let e : Cube n 3 := fun _ ↦ 3
  have rb : rank b = 0 := by simp [rank,b]
  have re : rank e = 3*n := by simp [rank,e,Nat.mul_comm]
  have anchor : score f b=0 := by simp [score,f,b]
  have only (x : Cube n 3) (hx : score f x=0) : x=b := by
    let U := univ.filter fun i ↦ x i≠0
    have sc : score f x = (U.card : Colour 3 k) := by unfold score f U; exact sum_boole _ _
    have divides := (ZMod.natCast_eq_zero_iff _ _).mp (sc ▸ hx)
    have cap : U.card < 3*k+1 := lt_of_le_of_lt (by simpa using card_le_univ U) small
    have empty := card_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt divides cap)
    funext i; change x i=0; by_contra hi
    have h : i∈U := mem_filter.mpr ⟨mem_univ _,hi⟩; simp [empty] at h
  obtain ⟨x,_,_,rx⟩ := DThree.exists_at_offset (show b≤e from fun i ↦ by simp [b,e])
    (3*k+1) (by rw [rb,re]; omega)
  rw [rb,zero_add] at rx
  refine ⟨f,b,anchor,?_,x,?_,?_⟩
  · intro x y hx hy _ ne; exact (ne ((only _ hx).trans (only _ hy).symm)).elim
  · simp [rb,rx,Nat.ModEq]
  · intro hx; rw [only _ hx,rb] at rx; omega

end
end WeightedChains.AdditiveFibres
