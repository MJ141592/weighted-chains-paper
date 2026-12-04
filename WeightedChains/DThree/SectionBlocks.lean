import WeightedChains.DThree.SectionPhases
import WeightedChains.DThree.SectionBoundary
import WeightedChains.DThree.PhaseBlocks

/-! Complete suffix phases force one global phase when the suffix has at least
`k` coordinates and the full cube has at least `2*k` coordinates. -/
namespace WeightedChains.DThree.SectionPhases
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section
variable {a b k : ℕ}

/-- Two ranks can be realized comparably on `d` moving coordinates if the
rank increment is at most `3*d` and both ranks lie in the cube. -/
private theorem short_ranks {n d l h : ℕ} (dn : d ≤ n) (lh : l≤h) (hi : h≤3*n)
    (gap : h-l ≤ 3*d) : ∃ x y : Word n,
    rank x=l ∧ rank y=h ∧ x≤y ∧ hammingDistance x y≤d := by
  obtain ⟨e,rfl⟩ : ∃ e, n=e+d := ⟨n-d,by omega⟩
  let t := min l (3*e)
  have tl : t≤l := min_le_left ..
  obtain ⟨u,ru⟩ := rank_realized (min_le_right l (3*e))
  obtain ⟨v,rv⟩ : ∃ v : Word d, rank v=l-t := rank_realized (by dsimp [t]; omega)
  have top : rank (⊤ : Word d)=3*d := by simp [rank,Pi.top_apply,Nat.mul_comm]
  obtain ⟨w,vw,_,rw'⟩ := DThree.exists_at_offset (le_top : v≤⊤) (h-l) (by rw [rv,top]; dsimp [t]; omega)
  let E := standard e d
  refine ⟨E.equiv (u,v),E.equiv (u,w),?_,?_,(E.le_iff ..).mpr ⟨le_rfl,vw⟩,?_⟩
  · rw [E.rank_eq,rv,ru]; change t+(l-t)=l; omega
  · rw [E.rank_eq,rw',rv,ru]; change t+(l-t+(h-l))=h; omega
  · rw [E.dist_eq,Eventual.dist_self,zero_add]; exact dist_le _ _

private theorem phase_present {n : ℕ} (kn : k≤n) (j : Phase k) :
    ∃ x : Word n, phase k x=j := by
  obtain ⟨x,h⟩ := rank_realized (show j.val≤3*n by have := ZMod.val_lt j; omega)
  exact ⟨x,by simp [phase,h]⟩

private theorem forbidden (f : Word a → Phase k)
    (sep : KSeparated (prescribed (b:=b) f : Set (Word (a+b))) k)
    {x x' : Word a} {y y' : Word b} (xx : x≤x') (yy : y≤y') (ne : x≠x')
    (near : hammingDistance x x'+hammingDistance y y'≤k)
    (first : phase k y=f x) (last : phase k y'=f x') : False := by
  let E := standard a b
  have h := sep ((mem_prescribed f x y).mpr first) ((mem_prescribed f x' y').mpr last)
    ((E.le_iff ..).mpr ⟨xx,yy⟩) (fun e ↦ ne (congrArg Prod.fst (E.equiv.injective e)))
  rw [Blocks.dist_eq] at h; omega

private theorem proper_classes (f : Word a → Phase k) (kb : k≤b)
    (sep : KSeparated (prescribed (b:=b) f : Set (Word (a+b))) k) (s : Phase k) :
    KSeparated {x | f x=s} k := by
  intro x x' hx hx' le ne; by_contra! near
  obtain ⟨v,hv⟩ := phase_present kb s
  exact forbidden f sep le (le_refl v) ne (by simpa [Eventual.dist_self] using near)
    (hv.trans hx.symm) (hv.trans hx'.symm)

/-- The map from prefix words to prescribed phases factors through a
permutation of the prefix phases. -/
private theorem permutes (hk : 2≤k) (ka : k<a) (kb : k≤b)
    (f : Word a → Phase k) (sep : KSeparated (prescribed (b:=b) f : Set (Word (a+b))) k) :
    ∃ p : Phase k ≃ Phase k, ∀ x, f x=p (phase k x) := by
  classical
  have proper := proper_classes f kb sep
  have classes (s : Phase k) := colour_class_eq_residue hk ka f (ZMod.card _) proper s
  have iff_phase (x y : Word a) : f x=f y ↔ phase k x=phase k y := by
    obtain ⟨u,hu⟩ := classes (f x)
    have cx (y : Word a) : f y=f x ↔ phase k y=u := by
      have h := Finset.ext_iff.mp hu y; simpa using h
    have ox := (cx x).mp rfl
    exact ⟨fun h ↦ ox.trans ((cx y).mp h.symm).symm, fun h ↦ ((cx y).mpr (h.symm.trans ox)).symm⟩
  choose w hw using phase_present (k:=k) ka.le
  let g (j : Phase k) := f (w j)
  have inj : Function.Injective g := fun j l e ↦ by simpa [hw] using (iff_phase _ _).mp e
  refine ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩,fun x ↦ ?_⟩
  exact (iff_phase x _).mpr (hw _).symm

/-- At dimension k the proper classes are precisely the absolute ranks. -/
private theorem permutes_exact (f : Word k → Phase k)
    (proper : ∀ s, KSeparated {x | f x=s} k) :
    ∃ p : Phase k ≃ Phase k, ∀ x, f x=p (phase k x) := by
  classical
  have inject {T : Finset (Word k)} (ht : Test k T) : Set.InjOn f (T : Set (Word k)) := by
    intro x hx y hy he
    by_contra ne
    obtain ⟨le|le,dist⟩ := ht.2 _ hx _ hy
    · exact dist.not_gt (proper (f y) he rfl le ne)
    · rw [hammingDistance_comm] at dist
      exact dist.not_gt (proper (f y) rfl he le (Ne.symm ne))
  have hits (s : Phase k) {T : Finset (Word k)} (ht : Test k T) : (T.filter (fun z ↦ f z=s)).card=1 := by
    have eq : T.image f=univ := eq_univ_of_card _ (by rw [card_image_of_injOn (inject ht),ht.1,ZMod.card])
    obtain ⟨w,hw,ws⟩ := mem_image.mp (eq ▸ mem_univ s)
    apply card_eq_one.mpr; refine ⟨w,?_⟩; ext z; simp only [mem_filter,mem_singleton]
    exact ⟨fun ⟨hz,fs⟩ ↦ inject ht hz hw (fs.trans ws.symm),fun e ↦ e ▸ ⟨hw,ws⟩⟩
  have equal {x y : Word k} (he : rank x=rank y) : f x=f y := by
    let B := univ.filter fun z ↦ f z=f y
    have sw {p x' y' u : Word k} (px : p≤x') (xu : x'≤u) (py : p≤y') (yu : y'≤u)
        (rx : rank x'=rank p+1) (ry : rank y'=rank p+1) (ru : rank u=rank p+2) : x'∈B ↔ y'∈B := by
      obtain ⟨P,hP⟩ := interval_path (⊥ : Word k) p bot_le
      obtain ⟨Q,hQ⟩ := interval_path u (⊤ : Word k) le_top
      have counts (z : Word k) (pz : p≤z) (zu : z≤u) (rz : rank z=rank p+1) :
          ((P∪Q).filter (fun z ↦ f z=f y)).card + (if f z=f y then 1 else 0)=1 := by
        have h := hits (f y) (hP.bridge hQ bot_le le_top pz zu rz (by omega)).full_test
        have out : z∉P∪Q := by
          intro hz; rcases mem_union.mp hz with hp|hq
          · have := rank_mono (hP.bounds _ hp).2; omega
          · have := rank_mono (hQ.bounds _ hq).1; omega
        by_cases zy : f z=f y <;> simpa [filter_insert,zy,out] using h
      have a := counts x' px xu rx; have b := counts y' py yu ry
      simp only [B,mem_filter,mem_univ,true_and]; split_ifs at * <;> simp_all
    have h := same_rank_of_diamonds sw x y he
    simpa [B] using h
  have ranks {x y : Word k} (same : phase k x=phase k y) : rank x=rank y := by
    have bound (x : Word k) : rank x<3*k+1 := by
      have high := rank_mono (le_top : x≤⊤); have top : rank (⊤ : Word k)=3*k := by simp [rank,Pi.top_apply,Nat.mul_comm]
      omega
    have h := (ZMod.natCast_eq_natCast_iff ..).mp same
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (bound x),Nat.mod_eq_of_lt (bound y)] using h
  choose w hw using phase_present (k:=k) (le_refl k)
  let g (j : Phase k) := f (w j)
  have fx (x : Word k) : f x=g (phase k x) := equal (ranks (hw _).symm)
  obtain ⟨T,ht,_⟩ := test_through (⊥ : Word k)
  have inj : Function.Injective g := by
    intro j l h
    obtain ⟨x,hx,rfl⟩ := ht.phase_exists j
    obtain ⟨y,hy,rfl⟩ := ht.phase_exists l
    exact congrArg (phase k) (inject ht hx hy ((fx x).trans (h.trans (fx y).symm)))
  exact ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩,fx⟩

private theorem affine_from_rises (hk : 2≤k) (p : Phase k ≃ Phase k)
    (rise : ∀ j (d : ℕ), 1≤d → d≤3 → (p j).val < (p (j+d)).val →
      (p j).val + (3*k+1-3) ≤ (p (j+d)).val) : ∃ s, ∀ j, p j=s-j := by
  let num : Phase k ≃ Fin (3*k+1) := (ZMod.finEquiv _).symm.toEquiv
  obtain ⟨s,h0,ht⟩ := PhaseBlocks.reversed_cycle (show 7≤3*k+1 by omega) (p.trans num) rise
  change (p s).val = 0 at h0
  have zero : p s=0 := ZMod.val_injective _ (by rw [h0,ZMod.val_zero])
  refine ⟨s,fun j ↦ ?_⟩
  by_cases eq : j=s
  · subst j; simp [zero]
  let t := (j-s).val
  have tc : (t : Phase k)=j-s := ZMod.natCast_zmod_val _
  have tl := ZMod.val_lt (j-s)
  have pos : 1≤t := by
    by_contra! h
    have z : t=0 := by omega
    rw [z,Nat.cast_zero] at tc
    exact eq (sub_eq_zero.mp tc.symm)
  have hh := ht t pos (by omega)
  change (p (s+t)).val = 3*k+1-t at hh
  rw [tc,add_sub_cancel] at hh
  calc p j = ((p j).val : Phase k) := (ZMod.natCast_zmod_val _).symm
       _ = ((3*k+1-t : ℕ) : Phase k) := by rw [hh]
       _ = s-j := by rw [Nat.cast_sub (by omega),ZMod.natCast_self,tc]; abel

/-- If `a>k` and `b≥k`, a separated family prescribed by full suffix phases
is an ordinary rank residue, without an upper bound on either block size. -/
theorem coherent_of_large_prefix (hk : 2≤k) (ka : k<a) (kb : k≤b) (f : Word a → Phase k)
    (sep : KSeparated (prescribed (b:=b) f : Set (Word (a+b))) k) :
    ∃ s, prescribed (b:=b) f=family (a+b) k s := by
  classical
  obtain ⟨p,hp⟩ := permutes hk ka kb f sep
  have rises (j : Phase k) (d : ℕ) (hd : 1≤d) (dd : d≤3) (lt : (p j).val < (p (j+d)).val) :
      (p j).val+(3*k+1-3)≤(p (j+d)).val := by
    by_contra! small
    have jlt := ZMod.val_lt j
    obtain ⟨x,x',rx,rx',xx,hn⟩ := short_ranks (show 1≤a by omega) (show j.val≤j.val+d by omega) (by omega) (by omega)
    have j1 : phase k x=j := by simp [phase,rx]
    have j2 : phase k x'=j+d := by simp [phase,rx']
    obtain ⟨y,y',ry,ry',yy,dm⟩ := short_ranks (show k-1≤b by omega) lt.le
      (by have := ZMod.val_lt (p (j+d)); omega) (by omega)
    apply forbidden f sep xx yy (fun e ↦ by rw [e,rx'] at rx; omega) (by omega)
    · rw [hp,j1]; simp [phase,ry]
    · rw [hp,j2]; simp [phase,ry']
  obtain ⟨s,hs⟩ := affine_from_rises hk p rises
  refine ⟨s,?_⟩; ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := (standard a b).equiv.surjective z
  rw [mem_prescribed,mem_family,phase_pair,hp,hs]
  constructor <;> intro eq <;> linear_combination eq

/-- With two blocks of exactly k coordinates, the finite prefix and suffix
ranks both range from 0 to 3k. Short rises of the permutation and its inverse
enforce the same constraint also across the endpoints. -/
theorem coherent_of_balanced (hk : 2 ≤ k) (f : Word k → Phase k)
    (sep : KSeparated (prescribed (b:=k) f : Set (Word (k+k))) k) :
    ∃ s, prescribed (b:=k) f=family (k+k) k s := by
  classical
  obtain ⟨p,hp⟩ := permutes_exact f (proper_classes f le_rfl sep)
  let m := 3*k+1
  have hm : 7 ≤ m := by dsimp [m]; omega
  let value (i : ℕ) := (p (i : Phase k)).val
  have bound (i : ℕ) : value i < m := ZMod.val_lt _
  have conflict {i j u v : ℕ} (ij : i < j) (jm : j < m) (rise : value i < value j)
      (budget : u+v ≤ k) (igap : j-i ≤ 3*u) (vgap : value j-value i ≤ 3*v) : False := by
    obtain ⟨x,x',rx,rx',xx,dx⟩ := short_ranks (show u ≤ k by omega) ij.le (show j ≤ 3*k by dsimp [m] at jm; omega) igap
    obtain ⟨y,y',ry,ry',yy,dy⟩ := short_ranks (show v ≤ k by omega) rise.le
      (show value j ≤ 3*k by have h := bound j; dsimp [m] at h; omega) vgap
    apply forbidden f sep xx yy (fun e ↦ by rw [e,rx'] at rx; omega) (by omega)
    · simp [hp,phase,rx,ry,value]
    · simp [hp,phase,rx',ry',value]
  have forward {i j : ℕ} (ij : i < j) (jm : j < m) (small : j ≤ i+3) (rise : value i < value j) :
      value i+(m-3) ≤ value j := by
    by_contra! h; exact conflict ij jm rise (u:=1) (v:=k-1) (by omega) (by omega) (by dsimp [m] at h; omega)
  have back {i j : ℕ} (ij : i < j) (jm : j < m) (small : value j ≤ value i+3) (rise : value i < value j) :
      i+(m-3) ≤ j := by
    by_contra! h; exact conflict ij jm rise (u:=k-1) (v:=1) (by omega) (by dsimp [m] at h; omega) (by omega)
  let q (i : ℕ) := m-1-value i
  have qb (i : ℕ) (_ : i < m) : q i < m := by dsimp [q]; omega
  have qi (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) (eq : q i=q j) : i=j := by
    have eqval : value i=value j := by dsimp [q] at eq; have := bound i; have := bound j; omega
    have eqcast := p.injective (ZMod.val_injective _ eqval)
    have h := (ZMod.natCast_eq_natCast_iff ..).mp eqcast
    change i % m = j % m at h
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h
  have qo (t : ℕ) (ht : t < m) : ∃ i < m, q i=t := by
    let r : Phase k := (m-1-t : ℕ)
    let z := p.symm r
    refine ⟨z.val,ZMod.val_lt _,?_⟩
    have eq : value z.val=m-1-t := by
      change (p ((z.val : ℕ) : Phase k)).val=_
      rw [ZMod.natCast_zmod_val]; simp only [z,Equiv.apply_symm_apply]; change ((m-1-t : ℕ) : Phase k).val=_
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show m-1-t < 3*k+1 by change m-1-t < m; omega)]
    dsimp [q]; rw [eq]; omega
  have qf (i j : ℕ) (ij : i < j) (jm : j < m) (small : j ≤ i+3) (drop : q j < q i) :
      q j+(m-3) ≤ q i := by
    have := bound i; have := bound j
    dsimp [q] at *; have := forward ij jm small (by omega); omega
  have qr (i j : ℕ) (ij : i < j) (jm : j < m) (small : q i ≤ q j+3) (drop : q j < q i) :
      i+(m-3) ≤ j := by
    have := bound i; have := bound j
    dsimp [q] at small drop; exact back ij jm (by omega) (by omega)
  have rises (j : Phase k) (d : ℕ) (pos : 1 ≤ d) (small : d ≤ 3) (h : (p j).val < (p (j+d)).val) :
      (p j).val+(3*k+1-3) ≤ (p (j+d)).val := by
    have jbound : j.val < m := ZMod.val_lt _
    have vj : value j.val=(p j).val := by simp [value]
    by_cases stay : j.val+d < m
    · have w : value (j.val+d)=(p (j+d)).val := by simp [value]
      rw [← vj,← w] at h ⊢; exact forward (by omega) stay (by omega) h
    · let z := j.val+d-m
      have zm : z < m := by dsimp [z]; omega
      have w : value z=(p (j+d)).val := by
        change (p ((j.val+d-m : ℕ) : Phase k)).val=_
        rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val]
        simp [m]
      rw [← vj,← w] at h ⊢
      have inp := bound j.val; have out := bound z
      have wrapped := SectionBoundary.wrap_of_short_inversions hm q qb qi qo qf qr
        (i:=j.val) (j:=z) (by dsimp [z]; omega) jbound (by dsimp [z]; omega) (by dsimp [q]; omega)
      dsimp [q] at wrapped
      change value j.val+(m-3) ≤ value z; omega
  obtain ⟨s,hs⟩ := affine_from_rises hk p rises
  refine ⟨s,?_⟩; ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := (standard k k).equiv.surjective z
  rw [mem_prescribed,mem_family,phase_pair,hp,hs]
  constructor <;> intro eq <;> linear_combination eq

private theorem coherent_of_prefix_ge (hk : 2 ≤ k) (ka : k ≤ a) (f : Word a → Phase k)
    (sep : KSeparated (prescribed (b:=k) f : Set (Word (a+k))) k) :
    ∃ s, prescribed (b:=k) f=family (a+k) k s := by
  rcases lt_or_eq_of_le ka with more|eq
  · exact coherent_of_large_prefix hk more le_rfl f sep
  · subst a; exact coherent_of_balanced hk f sep

/-- A single orientation of complete suffix phases forces a single global
phase as soon as the suffix has k coordinates and the total is at least 2k.
Any extra suffix coordinates can first be absorbed in the prefix. -/
theorem coherent_of_full_suffix (hk : 2≤k) (kb : k≤b) (large : 2*k≤a+b)
    (f : Word a → Phase k) (sep : KSeparated (prescribed (b:=b) f : Set (Word (a+b))) k) :
    ∃ s, prescribed (b:=b) f=family (a+b) k s := by
  classical
  obtain ⟨t,rfl⟩ : ∃ t, b=t+k := ⟨b-k,by omega⟩
  let P := standard a t
  let Q := standard t k
  let A := standard a (t+k)
  let E := standard (a+t) k
  let g (u : Word (a+t)) := f (P.equiv.symm u).1 - phase k (P.equiv.symm u).2
  have score (x : Word a) (v : Word t) : g (P.equiv (x,v)) = f x-phase k v := by simp [g]
  have equiv_mem (x : Word a) (v : Word t) (y : Word k) :
      E.equiv (P.equiv (x,v),y)∈prescribed g ↔ A.equiv (x,Q.equiv (v,y))∈prescribed f := by
    rw [mem_prescribed,mem_prescribed,score,phase_pair]
    constructor <;> intro he <;> linear_combination he
  have proper : KSeparated (prescribed (b:=k) g : Set (Word ((a+t)+k))) k := by
    intro z z' hz hz' le ne
    obtain ⟨⟨u,y⟩,rfl⟩ := E.equiv.surjective z
    obtain ⟨⟨u',y'⟩,rfl⟩ := E.equiv.surjective z'
    obtain ⟨⟨x,v⟩,rfl⟩ := P.equiv.surjective u
    obtain ⟨⟨x',v'⟩,rfl⟩ := P.equiv.surjective u'
    obtain ⟨uu,yy⟩ := (E.le_iff ..).mp le
    obtain ⟨xx,vv⟩ := (P.le_iff ..).mp uu
    have neq : A.equiv (x,Q.equiv (v,y))≠A.equiv (x',Q.equiv (v',y')) := by
      intro e; obtain ⟨rfl,q⟩ := Prod.mk.inj (A.equiv.injective e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Q.equiv.injective q); exact ne rfl
    have far := sep ((equiv_mem ..).mp hz) ((equiv_mem ..).mp hz')
      ((A.le_iff ..).mpr ⟨xx,(Q.le_iff ..).mpr ⟨vv,yy⟩⟩) neq
    rw [A.dist_eq,Q.dist_eq] at far; rwa [E.dist_eq,P.dist_eq,Nat.add_assoc]
  obtain ⟨s,hs⟩ := coherent_of_prefix_ge hk (show k≤a+t by omega) g proper
  refine ⟨s,?_⟩; ext z
  obtain ⟨⟨x,u⟩,rfl⟩ := A.equiv.surjective z
  obtain ⟨⟨v,y⟩,rfl⟩ := Q.equiv.surjective u
  rw [← equiv_mem,hs,mem_family,mem_family,phase_pair,phase_pair,phase_pair,phase_pair,add_assoc]

/-- Fixing e arbitrary suffix digits leaves 4^e disjoint slices. If fewer
than this many vertices of the prescribed family are missing, at least one
slice retains every prescribed vertex, which already forces coherence. -/
theorem coherent_of_total_holes {e : ℕ} (B : Finset (Word (a+(e+b))))
    (f : Word a → Phase k) (hk : 2 ≤ k) (kb : k ≤ b) (large : 2*k ≤ a+b)
    (sep : KSeparated (B : Set (Word (a+(e+b)))) k)
    (few : ((prescribed (b:=e+b) f) \ B).card < 4^e) :
    ∃ r, prescribed (b:=e+b) f=family (a+(e+b)) k r := by
  classical
  let A := standard a (e+b)
  let Q := standard e b
  let P := standard a b
  let M := prescribed (b:=e+b) f \ B
  have good : ∃ v : Word e, ∀ x : Word a, ∀ y : Word b, phase k y=f x-phase k v →
      A.equiv (x,Q.equiv (v,y))∈B := by
    by_contra! every
    choose x y hp miss using every
    let h (v : Word e) : ↥M := ⟨A.equiv (x v,Q.equiv (v,y v)),by
      apply mem_sdiff.mpr; refine ⟨(mem_prescribed ..).mpr ?_,miss v⟩
      rw [phase_pair,hp]; abel⟩
    have inj : Function.Injective h := by
      intro u v he
      have eq := congrArg Subtype.val he
      exact congrArg Prod.fst (Q.equiv.injective (congrArg Prod.snd (A.equiv.injective eq)))
    have lower := Fintype.card_le_of_injective h inj
    rw [word_card,Fintype.card_coe] at lower
    exact (Nat.not_lt_of_ge lower) few
  obtain ⟨v,hv⟩ := good
  let g (x : Word a) := f x-phase k v
  have proper : KSeparated (prescribed (b:=b) g : Set (Word (a+b))) k := by
    intro z z' hz hz' le ne
    obtain ⟨⟨x,y⟩,rfl⟩ := P.equiv.surjective z
    obtain ⟨⟨x',y'⟩,rfl⟩ := P.equiv.surjective z'
    obtain ⟨xx,yy⟩ := (P.le_iff ..).mp le
    have neq : A.equiv (x,Q.equiv (v,y)) ≠ A.equiv (x',Q.equiv (v,y')) := by
      intro eq; obtain ⟨rfl,eq'⟩ := Prod.mk.inj (A.equiv.injective eq)
      obtain rfl := congrArg Prod.snd (Q.equiv.injective eq'); exact ne rfl
    have far := sep (hv x y ((mem_prescribed ..).mp hz)) (hv x' y' ((mem_prescribed ..).mp hz'))
      ((A.le_iff ..).mpr ⟨xx,(Q.le_iff ..).mpr ⟨le_rfl,yy⟩⟩) neq
    rwa [A.dist_eq,Q.dist_eq,Eventual.dist_self,zero_add,← P.dist_eq] at far
  obtain ⟨r,hr⟩ := coherent_of_full_suffix hk kb large g proper
  have score (x : Word a) : phase k x+g x=r := by
    obtain ⟨w,hw⟩ := phase_present kb (g x)
    have inside := (mem_prescribed g x w).mpr hw
    rwa [hr,mem_family,phase_pair,hw] at inside
  refine ⟨r+phase k v,?_⟩; ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := A.equiv.surjective z
  rw [mem_prescribed,mem_family,phase_pair]
  have eq := score x; change phase k x+(f x-phase k v)=r at eq
  constructor <;> intro hy
  · linear_combination hy+eq
  · linear_combination hy-eq

/-- Containment of a full phase in every parallel suffix section suffices. -/
theorem eq_residue_of_full_suffix (B : Finset (Word (a+b))) (f : Word a → Phase k)
    (hk : 2≤k) (kb : k≤b) (large : 2*k≤a+b)
    (sep : KSeparated (B : Set (Word (a+b))) k) (full : prescribed (b:=b) f ⊆ B) :
    ∃ r, B=family (a+b) k r := by
  obtain ⟨r,hr⟩ := coherent_of_full_suffix hk kb large f (fun hx hy le ne ↦ sep (full hx) (full hy) le ne)
  exact ⟨r,eq_of_contains_residue (by omega) B sep r (hr ▸ full)⟩

/-- The four-letter extremal inequality and equality classification follow
from complete phases in one orientation of suffix sections. -/
theorem extremal_of_full_suffix (B : Finset (Word (a+b))) (f : Word a → Phase k)
    (hk : 2≤k) (kb : k≤b) (large : 2*k≤a+b)
    (sep : KSeparated (B : Set (Word (a+b))) k) (full : prescribed (b:=b) f ⊆ B) :
    B.card ≤ (lowerResidueFinset (a+b) 3 k).card ∧
      (B.card = (lowerResidueFinset (a+b) 3 k).card →
        B=lowerResidueFinset (a+b) 3 k ∨ B=upperResidueFinset (a+b) 3 k) := by
  obtain ⟨r,hr⟩ := eq_residue_of_full_suffix B f hk kb large sep full
  rw [hr]; exact largest_residue hk (by omega) r

end
end WeightedChains.DThree.SectionPhases
