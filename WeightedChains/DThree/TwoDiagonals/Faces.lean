import WeightedChains.DThree.TwoDiagonals.Slices

/-! Agreement of the two possible middle ranks on overlapping coordinate slices. -/

namespace WeightedChains.DThree.TwoDiagonals
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Truncated Finset
noncomputable section

structure Face (n : ℕ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  a : Digit
  b : Digit
  sum : a.val+b.val=3

def Face.onWord {n : ℕ} (f : Face n) (x : Word n) := x f.i=f.a ∧ x f.j=f.b
def Face.coords {n : ℕ} (f : Face n) : Finset (Fin n) := {f.i,f.j}

private theorem two_places {α : Type*} [DecidableEq α] (i j a b : α) (ij : i ≠ j) (ab : a ≠ b) :
    ∃ p : Equiv.Perm α, p i = a ∧ p j = b := by
  let q := Equiv.swap i a
  have h : q j ≠ a := fun e ↦ ij (q.injective (by simpa [q] using e.symm))
  refine ⟨q.trans (Equiv.swap (q j) b),?_,?_⟩
  · simp [q,Equiv.swap_apply_of_ne_of_ne h.symm ab]
  · simp

def CentralOnly (n k : ℕ) := ∀ B : Finset (Word n), KSeparated (B : Set (Word n)) k →
    B.card = (lowerResidueFinset n 3 k).card →
    B = lowerResidueFinset n 3 k ∨ B = upperResidueFinset n 3 k

theorem face_choice_of {m k : ℕ}
    (B : Finset (Word (m+3))) (sep : KSeparated (B : Set (Word (m+3))) k)
    (ih : CentralOnly (m+1) k) (f : Face (m+3))
    (optimal : ∀ p, (fibre B p ![f.a,f.b]).card = (lowerResidueFinset (m+1) 3 k).card) :
    ∃ r, (r=lowerMiddleRank (m+3) 3 ∨ r=upperMiddleRank (m+3) 3) ∧
      ∀ x, f.onWord x → (x ∈ B ↔ rank x ≡ r [MOD 3*k+1]) := by
  let z : Word 2 := ![f.a,f.b]
  have hr : rank z = 3 := by simpa [rank,z,Fin.sum_univ_two] using f.sum
  let i := Fin.natAdd (m+1) (0 : Fin 2)
  let j := Fin.natAdd (m+1) (1 : Fin 2)
  have ij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i,j] at this
  obtain ⟨p,pi,pj⟩ := two_places f.i f.j i j f.ne ij
  have localChoice := ih (fibre B p z) (fibre_separated B sep p z) (optimal p)
  have free (x : Word (m+3)) (hx : f.onWord x) :
      ∃ u : Word (m+1), Diagonal.rotate p (Fin.append (m := m+1) (n := 2) u z) = x ∧ rank x = rank u+3 := by
    let y := (Diagonal.rotate p).symm x
    let u : Word (m+1) := fun v ↦ y (Fin.castAdd 2 v)
    have yi : y i = f.a := by
      change x (p.symm i) = f.a
      rw [← pi,p.symm_apply_apply]; exact hx.1
    have yj : y j = f.b := by
      change x (p.symm j) = f.b
      rw [← pj,p.symm_apply_apply]; exact hx.2
    have split : Fin.append (m := m+1) (n := 2) u z = y := by
      funext v
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) v
      · simp [u]
      · fin_cases b <;> simp [z,i,j] at yi yj ⊢ <;> first | exact yi.symm | exact yj.symm
    have rot : Diagonal.rotate p (Fin.append (m := m+1) (n := 2) u z) = x := by simp [split,y]
    refine ⟨u,rot,?_⟩
    have rr : rank (Diagonal.rotate p (Fin.append (m := m+1) (n := 2) u z)) =
        rank (Fin.append u z) := Equiv.sum_comp p (fun v ↦ ((Fin.append (m := m+1) (n := 2) u z) v).val)
    rw [rot,rank_join,hr] at rr
    exact rr
  have lift (r : ℕ) (h : fibre B p z = univ.filter (fun u : Word (m+1) ↦ rank u ≡ r [MOD 3*k+1]))
      (x : Word (m+3)) (hx : f.onWord x) : x ∈ B ↔ rank x ≡ r+3 [MOD 3*k+1] := by
    obtain ⟨u,e,ru⟩ := free x hx
    have mem : u ∈ fibre B p z ↔ x ∈ B := by simp [fibre,e]
    rw [← mem,h,ru]
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h ↦ h.add_right 3,Nat.ModEq.add_right_cancel' 3⟩
  rcases localChoice with h | h
  · refine ⟨lowerMiddleRank (m+1) 3+3,Or.inl ?_,lift _ h⟩
    dsimp [lowerMiddleRank]; omega
  · refine ⟨upperMiddleRank (m+1) 3+3,Or.inr ?_,lift _ h⟩
    dsimp [upperMiddleRank,lowerMiddleRank]; omega

private def Face.mass {n : ℕ} (f : Face n) (i : Fin n) : ℕ :=
  (if i=f.i then f.a.val else 0)+(if i=f.j then f.b.val else 0)

private theorem Face.total {n : ℕ} (f : Face n) : ∑ i, f.mass i = 3 := by
  simpa [Face.mass,sum_add_distrib] using f.sum

private def Face.flip {n : ℕ} (f : Face n) : Face n := ⟨f.i,f.j,f.ne,f.b,f.a,by have := f.sum; omega⟩

private theorem separating_middle {n r : ℕ} (f g : Face n) (d : Disjoint f.coords g.coords)
    (lo : 6 ≤ r) (hi : r+6 ≤ 3*n) : ∃ x : Word n, f.onWord x ∧ g.onWord x ∧ rank x=r := by
  have diff {v w} (h : v ∈ f.coords) (j : w ∈ g.coords) : v ≠ w := fun e ↦ disjoint_left.mp d h (e ▸ j)
  have fi : f.i ≠ g.i := diff (by simp [Face.coords]) (by simp [Face.coords])
  have fj : f.i ≠ g.j := diff (by simp [Face.coords]) (by simp [Face.coords])
  have gi : f.j ≠ g.i := diff (by simp [Face.coords]) (by simp [Face.coords])
  have gj : f.j ≠ g.j := diff (by simp [Face.coords]) (by simp [Face.coords])
  have budget (i : Fin n) : f.mass i+g.mass i+(f.flip.mass i+g.flip.mass i) ≤ 3 := by
    have hf := f.sum
    have hg := g.sum
    simp only [Face.mass,Face.flip]
    split_ifs <;> first | omega | grind [f.ne,g.ne]
  let low : Word n := fun i ↦ ⟨f.mass i+g.mass i,by have := budget i; omega⟩
  let back : Word n := fun i ↦ ⟨f.flip.mass i+g.flip.mass i,by have := budget i; omega⟩
  let high := reflect back
  have lr : rank low=6 := by simp [rank,low,sum_add_distrib,Face.total]
  have br : rank back=6 := by simp [rank,back,sum_add_distrib,Face.total]
  have highRank : rank high=n*3-6 := by simp [high,rank_reflect,br]
  have le : low ≤ high := by
    intro i
    change (low i).val ≤ (reflect back i).val
    rw [reflect_apply]
    change f.mass i+g.mass i ≤ 3-(f.flip.mass i+g.flip.mass i)
    have := budget i; omega
  obtain ⟨x,lx,xh,xr⟩ := exists_at_offset le (g := r-6) (by omega)
  have ha := f.sum
  have hb := g.sum
  have atpos (i : Fin n) : (low i).val ≤ (x i).val ∧ (x i).val ≤ (high i).val := ⟨lx i,xh i⟩
  refine ⟨x,⟨?_,?_⟩,⟨?_,?_⟩,by omega⟩
  all_goals
    apply Fin.ext
    first
    | have h := atpos f.i; change _ = f.a.val
    | have h := atpos f.j; change _ = f.b.val
    | have h := atpos g.i; change _ = g.a.val
    | have h := atpos g.j; change _ = g.b.val
    simp [low,high,back,reflect_apply,Face.mass,Face.flip,f.ne,f.ne.symm,g.ne,g.ne.symm,fi,fj,gi,gj,
      fi.symm,fj.symm,gi.symm,gj.symm] at h
    omega

private theorem connecting_face {n : ℕ} (hn : 5 ≤ n) (f g : Face n) (overlap : ¬ Disjoint f.coords g.coords) :
    ∃ h : Face n, Disjoint f.coords h.coords ∧ Disjoint g.coords h.coords := by
  let U := f.coords ∪ g.coords
  have fc : f.coords.card = 2 := by simp [Face.coords,f.ne]
  have gc : g.coords.card = 2 := by simp [Face.coords,g.ne]
  have inter : 0 < (f.coords ∩ g.coords).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp overlap)
  have union := card_union_add_card_inter f.coords g.coords
  let T := univ \ U
  have tc : 1 < T.card := by
    have h := card_sdiff_of_subset (subset_univ U)
    dsimp only [T,U] at *
    simp only [card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp tc
  let h : Face n := ⟨a,b,ne,0,3,rfl⟩
  have no (i) (hi : i ∈ T) : i ∉ f.coords ∧ i ∉ g.coords := by simpa [T,U] using (mem_sdiff.mp hi).2
  have na := no a ha
  have nb := no b hb
  refine ⟨h,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩ <;>
    intro i hi hi' <;> rcases (by simpa [h,Face.coords] using hi' : i=a ∨ i=b) with rfl | rfl <;> tauto

/-- Consistency of all the specified slices when every coordinate pair can
be assigned one allowed pair of complementary digits. -/
theorem common_orientation {m k : ℕ} (hk : 2 ≤ k) (hn : 5 ≤ m+3) (B : Finset (Word (m+3)))
    (allowed : Face (m+3) → Prop)
    (supply : ∀ f : Face (m+3), ∃ g, allowed g ∧ g.coords=f.coords)
    (rules : ∀ f : {f : Face (m+3) // allowed f},
      ∃ r, (r=lowerMiddleRank (m+3) 3 ∨ r=upperMiddleRank (m+3) 3) ∧
      ∀ x, f.val.onWord x → (x ∈ B ↔ rank x ≡ r [MOD 3*k+1])) :
    ∃ r, (r=lowerMiddleRank (m+3) 3 ∨ r=upperMiddleRank (m+3) 3) ∧
      ∀ f, allowed f → ∀ x, f.onWord x → (x ∈ B ↔ rank x ≡ r [MOD 3*k+1]) := by
  choose choice mid rule using rules
  have middle (f : {f : Face (m+3) // allowed f}) : 3*(m+3) ≤ 2*choice f+1 ∧ 2*choice f ≤ 3*(m+3)+1 := by
    rcases mid f with h | h <;> dsimp [upperMiddleRank,lowerMiddleRank] at h <;> omega
  have agree (f g : {f : Face (m+3) // allowed f}) (d : Disjoint f.val.coords g.val.coords) : choice f=choice g := by
    obtain ⟨x,fx,gx,rx⟩ := separating_middle (r := choice f) f.val g.val d (by have := middle f; omega) (by have := middle f; omega)
    have mem := (rule f x fx).mpr (by rw [rx])
    have con := (rule g x gx).mp mem
    rw [rx] at con
    have a := middle f
    have b := middle g
    by_contra ne
    have small : (choice f-choice g < 3*k+1) ∧ (choice g-choice f < 3*k+1) := by omega
    rcases le_total (choice f) (choice g) with le | le
    · have dv := (Nat.modEq_iff_dvd' le).mp con
      exact (Nat.le_of_dvd (by omega) dv).not_gt small.2
    · have dv := (Nat.modEq_iff_dvd' le).mp con.symm
      exact (Nat.le_of_dvd (by omega) dv).not_gt small.1
  let f₀ : Face (m+3) := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this,0,3,rfl⟩
  obtain ⟨g₀,ok,_⟩ := supply f₀
  let f : {g : Face (m+3) // allowed g} := ⟨g₀,ok⟩
  refine ⟨choice f,mid f,?_⟩
  intro g₁ og x hx
  let g : {g : Face (m+3) // allowed g} := ⟨g₁,og⟩
  have e : choice f = choice g := by
    by_cases d : Disjoint f.val.coords g.val.coords
    · exact agree f g d
    · obtain ⟨h,a,b⟩ := connecting_face hn f.val g.val d
      obtain ⟨v,ov,ev⟩ := supply h
      let w : {g : Face (m+3) // allowed g} := ⟨v,ov⟩
      exact (agree f w (by simpa only [w,ev] using a)).trans (agree g w (by simpa only [w,ev] using b)).symm
  rw [e]
  exact rule g x hx

/-- The orientation of every complementary-pair slice agrees. -/
theorem pinned_middle {m k : ℕ} (hk : 2 ≤ k) (hn : 5 ≤ m+3) (lim : m+3 ≤ 2*k+2)
    (B : Finset (Word (m+3))) (sep : KSeparated (B : Set (Word (m+3))) k)
    (eq : B.card = (lowerResidueFinset (m+3) 3 k).card) (ih : CentralOnly (m+1) k) :
    ∃ r, (r=lowerMiddleRank (m+3) 3 ∨ r=upperMiddleRank (m+3) 3) ∧
      ∀ x, rank x=r → (∃ f : Face (m+3), f.onWord x) → x ∈ B := by
  obtain ⟨r,mid,rule⟩ := common_orientation hk hn B (fun _ ↦ True) (fun f ↦ ⟨f,trivial,rfl⟩) (by
    intro f
    apply face_choice_of B sep ih f.val
    intro p
    exact fibre_equality hk lim B sep eq p _ (by simp [rank,Fin.sum_univ_two,f.val.sum]))
  refine ⟨r,mid,?_⟩
  rintro x hr ⟨f,hf⟩
  exact (rule f trivial x hf).mpr (hr ▸ Nat.ModEq.refl _)

end
end WeightedChains.DThree.TwoDiagonals
