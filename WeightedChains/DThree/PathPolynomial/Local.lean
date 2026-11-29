import WeightedChains.DThree.PathPolynomial.Squares
import WeightedChains.DThree.Eventual.Packing

/-! The twenty maximal paths of a four-by-four square.
A candidate chooses the horizontal digit at each of the five interior ranks. -/

namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube WeightedChains.DThree.Eventual Finset

abbrev Choice := Fin 2 × Fin 3 × Fin 4 × Fin 3 × Fin 2

def cell (a b : ℕ) : Cell := (⟨a%4,Nat.mod_lt _ (by omega)⟩,⟨b%4,Nat.mod_lt _ (by omega)⟩)

def cells (p : Choice) : List Cell :=
  let ⟨a,b,c,d,e⟩ := p
  [cell 0 0,cell a.val (1-a.val),cell b.val (2-b.val),cell c.val (3-c.val),
   cell (d.val+1) (3-d.val),cell (e.val+2) (3-e.val),cell 3 3]

private def below (u v : Cell) : Bool :=
  Nat.ble u.1.val v.1.val && Nat.ble u.2.val v.2.val

private theorem below_iff {u v : Cell} : below u v = true ↔ u ≤ v := by
  simp only [below, Bool.and_eq_true, Nat.ble_eq]
  rfl

def allowed (p : Choice) : Bool :=
  (cells p).all fun u ↦ (cells p).all fun v ↦ below u v || below v u

def choices : List Choice :=
  (List.finRange 2).flatMap fun a ↦ (List.finRange 3).flatMap fun b ↦
  (List.finRange 4).flatMap fun c ↦ (List.finRange 3).flatMap fun d ↦
  (List.finRange 2).map fun e ↦ (a,b,c,d,e)

def paths : List Choice := choices.filter allowed

theorem mem_choices (p : Choice) : p ∈ choices := by
  rcases p with ⟨a,b,c,d,e⟩
  simp [choices,List.mem_flatMap,List.mem_finRange]

/-- The five types of paths distinguish their unordered digit pairs at ranks 2, 3 and 4. -/
def pattern (p : Choice) : Fin 5 :=
  if p.2.2.1=0 ∨ p.2.2.1=3 then 0
  else if p.2.1=1 then (if p.2.2.2.1=1 then 4 else 3)
  else if p.2.2.2.1=1 then 2 else 1

/-- Eight divided by the number of labelled paths having this trace. -/
def copies : Fin 5 → ℕ := ![4,4,2,2,1]

def incidence (t : Fin 5) (u : Cell) : ℕ :=
  ∑ p ∈ paths.toFinset, if pattern p = t ∧ u ∈ cells p then copies t else 0

private theorem checked_paths : paths.all (fun p ↦ (cells p).toFinset.card == 7) = true := by rfl

theorem path_nodup {p : Choice} (hp : p ∈ paths) : (cells p).Nodup := by
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (cells p : Multiset Cell))).mp
  exact beq_iff_eq.mp (List.all_eq_true.mp checked_paths p hp)

theorem path_test {p : Choice} (hp : p ∈ paths) : SquareTest (cells p).toFinset := by
  refine ⟨beq_iff_eq.mp (List.all_eq_true.mp checked_paths p hp),?_⟩
  intro u hu v hv
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.mem_filter.mp hp).2
    u (List.mem_toFinset.mp hu)) v (List.mem_toFinset.mp hv)
  simpa only [Bool.or_eq_true, below_iff] using h

private theorem eq_of_level_le {a b : Cell} (h : a ≤ b)
    (e : a.1.val + a.2.val = b.1.val + b.2.val) : a = b := by
  have h₁ : a.1.val ≤ b.1.val := h.1
  have h₂ : a.2.val ≤ b.2.val := h.2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def level (u : Cell) : Fin 7 := ⟨u.1.val+u.2.val,by have := u.1.isLt; have := u.2.isLt; omega⟩

/-- Every seven-element chain occurs on the finite list, including paths
that cross the diagonal more than once. -/
theorem square_path {S : Finset Cell} (hs : SquareTest S) : ∃ p ∈ paths, (cells p).toFinset = S := by
  have linj : Set.InjOn level (S : Set Cell) := by
    intro a ha b hb he
    have e := congrArg Fin.val he
    change a.1.val+a.2.val = b.1.val+b.2.val at e
    exact (hs.2 _ ha _ hb).elim (fun h ↦ eq_of_level_le h e) (fun h ↦ (eq_of_level_le h e.symm).symm)
  have hall : S.image level = univ := eq_univ_of_card _ (by rw [card_image_of_injOn linj,hs.1]; rfl)
  have h (r : Fin 7) : ∃ u ∈ S, level u = r := mem_image.mp (hall ▸ mem_univ r)
  choose x hx hr using h
  have hsum (r : Fin 7) : (x r).1.val + (x r).2.val = r.val := congrArg Fin.val (hr r)
  let a : Fin 2 := ⟨(x 1).1.val,by have := hsum 1; change _ + _ = 1 at this; omega⟩
  let b : Fin 3 := ⟨(x 2).1.val,by have := hsum 2; change _ + _ = 2 at this; omega⟩
  let d : Fin 3 := ⟨(x 4).1.val-1,by have := (x 4).1.isLt; omega⟩
  let e : Fin 2 := ⟨(x 5).1.val-2,by have := (x 5).1.isLt; omega⟩
  let p : Choice := (a,b,(x 3).1,d,e)
  have eqc : cells p = (List.finRange 7).map x := by
    change cells p = [x 0,x 1,x 2,x 3,x 4,x 5,x 6]
    simp only [cells,p,a,b,d,e,List.cons.injEq,and_true]
    repeat' apply And.intro
    all_goals
      apply Prod.ext <;> apply Fin.ext
      all_goals
        simp only [cell]
        have h0 := hsum 0; have h1 := hsum 1; have h2 := hsum 2; have h3 := hsum 3
        have h4 := hsum 4; have h5 := hsum 5; have h6 := hsum 6
        change _ + _ = 0 at h0; change _ + _ = 1 at h1; change _ + _ = 2 at h2
        change _ + _ = 3 at h3; change _ + _ = 4 at h4; change _ + _ = 5 at h5
        change _ + _ = 6 at h6
        omega
  have eqS : (cells p).toFinset = S := by
    ext u
    simp only [eqc,List.mem_toFinset,List.mem_map,List.mem_finRange,true_and]
    exact ⟨fun ⟨r,he⟩ ↦ he ▸ hx r,fun hu ↦ ⟨level u,linj (hx _) hu (hr _)⟩⟩
  refine ⟨p,List.mem_filter.mpr ⟨mem_choices _,?_⟩,eqS⟩
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  simpa only [Bool.or_eq_true, below_iff] using
    hs.2 u (eqS ▸ List.mem_toFinset.mpr hu) v (eqS ▸ List.mem_toFinset.mpr hv)

end WeightedChains.DThree.PathPolynomial
