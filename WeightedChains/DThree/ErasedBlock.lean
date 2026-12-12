import WeightedChains.DThree.RelativeOrbit
import WeightedChains.DThree.SquareSortedTypes

/-!
# Common peak witnesses after erasure

A small block of mask bits changes a bounded set of slots. Put the extreme
digit there and match the resulting envelope to the nearest peak. Moving
the entire peak clique by the same permutation then works for every
completion. The inequalities use only counts and integer slack.
-/
namespace WeightedChains.DThree.RelativeOrbit
open WeightedChains.Cube Diagonal Finset LabelledOrbitBound PathSwitching
open SquareSortedTypes SquareOrbitCover MaskExpansion OrbitMasks
open TriangleCoupling (WordConflict)
noncomputable section
variable {n k m : ℕ}

theorem rotate_of_type {x y : Word n} (eq : typeOf x = typeOf y) :
    ∃ π, rotate π y = x := by
  by_contra! h
  have zero : orbitSum {x} y = 0 := by
    simp [orbitSum, marks, h]
  have pos : 0 < orbitSum {x} x := by
    exact sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨1,mem_univ _,by
      simp [marks, show rotate (1 : Perm n) x = x from rfl]⟩
  rw [orbitSum_same_type {x} (congrFun eq),zero] at pos
  exact lt_irrefl _ pos

private theorem match_aux {u v : Word n} {P Q : Type} [Fintype P] [Fintype Q]
    (A : Arrangement u v P Q) :
    ∃ z, typeOf z = typeOf v ∧ u ≤ z ∧ hammingDistance u z = Fintype.card P := by
  refine ⟨A.switched (fun _ ↦ true) (fun _ ↦ true),?_,A.le_switched _ _,A.full_distance⟩
  simp only [Arrangement.switched,typeOf_rotate]

private theorem matched {u v : Word n} (ord : u ≤ v) :
    ∃ z, typeOf z = typeOf v ∧ u ≤ z ∧ hammingDistance u z = typeDistance u v := by
  rw [typeDistance,← PathRealization.card_paths ord]
  exact match_aux (PathRealization.arrangement ord)

/-- Matching ordered types can be done with equality in the histogram
distance lower bound. -/
theorem closest (x y : Word n) (le : TailLE (typeOf x) (typeOf y)) :
    ∃ π : Perm n, x ≤ rotate π y ∧ hammingDistance x (rotate π y) = typeDistance x y := by
  let u := sortedWord n (typeOf x)
  let v := sortedWord n (typeOf y)
  have hu : typeOf u = typeOf x := type_sortedWord (sum_typeOf x)
  have hv : typeOf v = typeOf y := type_sortedWord (sum_typeOf y)
  have order : u ≤ v := sortedWord_le le
  obtain ⟨z,hz,uz,dist⟩ := matched order
  obtain ⟨σ,eq⟩ := rotate_of_type hu.symm
  obtain ⟨π,hπ⟩ := rotate_of_type ((typeOf_rotate σ z).trans (hz.trans hv))
  refine ⟨π,?_⟩
  rw [hπ,← eq,rotate_distance,dist]
  exact ⟨fun i ↦ uz (σ i),by rw [typeDistance,typeDistance,typeOf_rotate,hv]⟩

private theorem closest_down (x y : Word n) (le : TailLE (typeOf y) (typeOf x)) :
    ∃ π : Perm n, rotate π y ≤ x ∧ hammingDistance x (rotate π y) = typeDistance x y := by
  obtain ⟨σ,hs,dist⟩ := closest y x le
  have eq : rotate σ⁻¹ (rotate σ x) = x := by
    funext i; change x (σ (σ⁻¹ i)) = x i; simp
  refine ⟨σ⁻¹,?_,?_⟩
  · exact (show rotate σ⁻¹ y ≤ rotate σ⁻¹ (rotate σ x) from
      fun i ↦ hs (σ⁻¹ i)).trans_eq eq
  · rw [typeDistance_comm, ← dist, ← rotate_distance σ⁻¹ y (rotate σ x),eq,hammingDistance_comm]

def Margin (l : ℕ) (x y : Word n) : Prop :=
  let a := typeOf x
  let b := typeOf y
  a 1 + a 2 + a 3 + l ≤ b 1 + b 2 + b 3 ∧
  a 2 + a 3 + l ≤ b 2 + b 3 ∧ a 3 + l ≤ b 3

private theorem changed {x y : Word n} {l : ℕ} (h : hammingDistance x y ≤ l)
    (i : Fin 4) : typeOf x i ≤ typeOf y i + l := by
  have sub : (univ.filter fun j ↦ x j = i) ⊆
      (univ.filter fun j ↦ y j = i) ∪ differingCoordinates x y := by
    intro j hj
    simp only [mem_filter,differingCoordinates,mem_union] at hj ⊢
    grind
  exact le_trans (card_le_card sub)
    ((card_union_le ..).trans (Nat.add_le_add_left h _))

private theorem changed_dist {x y z : Word n} {l : ℕ} (h : hammingDistance z x ≤ l) :
    typeDistance z y ≤ typeDistance x y + 4*l := by
  unfold typeDistance
  calc
    _ ≤ ∑ i, ((typeOf x i - typeOf y i) + l) := sum_le_sum fun i _ ↦ by
      have := changed h i
      omega
    _ = _ := by simp [sum_add_distrib]

/-- The nearer end of the peak clique is separated from the varying
word by enough room in every upper tail. -/
def Room (k l : ℕ) (C : Finset ℕ) (p : ℕ → Word n) (x : Word n) : Prop :=
  (∀ i ∈ C, typeOf x ≠ typeOf (p i)) ∧
  ∃ j ∈ C, typeDistance x (p j) + 5*l + 1 ≤ k ∧
    (∀ i ∈ C, hammingDistance (p j) (p i) ≤ 1) ∧
    ((Margin (3*l) x (p j) ∧ ∀ i ∈ C, p j ≤ p i) ∨
     (Margin (3*l) (p j) x ∧ ∀ i ∈ C, p i ≤ p j))

private theorem envelope {I : Type*} {x : Word n} (v : I → Word n)
    (symm : ∀ u, typeOf (v u) = typeOf x) (a : I)
    (S : Finset (Fin n)) (agree : ∀ u i, i ∉ S → v u i = v a i)
    {C : Finset ℕ} {p : ℕ → Word n} {l : ℕ}
    (width : S.card ≤ l) (room : Room k l C p x) :
    ∃ σ, ∀ u i, i ∈ C → WordConflict k (v u) (rotate σ (p i)) := by
  obtain ⟨neq,j,hj,fit,diam,side⟩ := room
  let t (b : Fin 4) : Word n := fun i ↦ if i ∈ S then b else v a i
  have near (u : I) (b : Fin 4) : hammingDistance (v u) (t b) ≤ l := by
    apply le_trans _ width
    apply card_le_card
    intro i hi
    by_contra h
    exact (mem_filter.mp hi).2 (by simp [t,h,agree u i h])
  have reach (b) : typeDistance (t b) (p j) + l + 1 ≤ k := by
    have h := changed_dist (y := p j) (show hammingDistance (t b) (v a) ≤ l by
      rw [hammingDistance_comm]; exact near a b)
    unfold typeDistance at h fit ⊢
    rw [symm] at h
    omega
  have finish (b) (σ : Perm n)
      (eq : hammingDistance (t b) (rotate σ (p j)) = typeDistance (t b) (p j))
      (comp : ∀ u i, i ∈ C → v u ≤ rotate σ (p i) ∨ rotate σ (p i) ≤ v u) :
      ∀ u i, i ∈ C → WordConflict k (v u) (rotate σ (p i)) := by
    intro u i hi
    refine ⟨fun e ↦ neq i hi ((symm u).symm.trans
      ((congrArg typeOf e).trans (typeOf_rotate σ (p i)))),comp _ _ hi,?_⟩
    have triangle (a b c : Word n) : hammingDistance a c ≤ hammingDistance a b + hammingDistance b c :=
      hammingDist_triangle a b c
    have h := triangle (v u) (t b) (rotate σ (p j))
    have h' := triangle (v u) (rotate σ (p j)) (rotate σ (p i))
    rw [rotate_distance] at h'
    have := near u b
    have := reach b
    have := diam i hi
    omega
  rcases side with ⟨low,lo⟩|⟨high,hi⟩
  · have ch := changed (show hammingDistance (t 3) (v a) ≤ l by
      rw [hammingDistance_comm]; exact near a 3)
    simp only [symm] at ch
    have le : TailLE (typeOf (t 3)) (typeOf (p j)) := by
      unfold TailLE
      dsimp [Margin] at low
      have := ch 1; have := ch 2; have := ch 3
      omega
    obtain ⟨σ,hσ,eq⟩ := closest _ _ le
    refine ⟨σ,finish _ σ eq fun u i h ↦ Or.inl ?_⟩
    have up : v u ≤ t 3 := by
      intro r; simp only [t]; split
      · exact Fin.le_last _
      next hr => exact le_of_eq (agree u r hr)
    exact up.trans (hσ.trans (fun r ↦ lo i h (σ r)))
  · have ch := changed (near a 0)
    simp only [symm] at ch
    have le : TailLE (typeOf (p j)) (typeOf (t 0)) := by
      unfold TailLE
      dsimp [Margin] at high
      have := ch 1; have := ch 2; have := ch 3
      omega
    obtain ⟨σ,hσ,eq⟩ := closest_down _ _ le
    refine ⟨σ,finish _ σ eq fun u i h ↦ Or.inr ?_⟩
    have dn : t 0 ≤ v u := by
      intro r; simp only [t]; split
      · exact Fin.zero_le _
      next hr => exact ge_of_eq (agree u r hr)
    exact (show rotate σ (p i) ≤ rotate σ (p j) from fun r ↦ hi i h (σ r)).trans
      (hσ.trans dn)

variable {x y : Word n} {P Q : Type} [Fintype P]
variable (A : Arrangement x y P Q)

private theorem covered (r : Round) (J : Finset (Fin (Fintype.card P)))
    (z : ↥(Jᶜ) → Fin 2) :
    ∃ S : Finset (Fin n), S.card ≤ 3*J.card ∧
      ∀ u v : Cube (Fintype.card P) 1, ProjectionEntropy.restriction Jᶜ u = z →
        ProjectionEntropy.restriction Jᶜ v = z → ∀ i ∉ S,
          A.roundPerm r (bits u) i = A.roundPerm r (bits v) i := by
  classical
  let e := Fintype.equivFin P
  let G (p : P) := univ.image (fun h : Fin (A.path p).length ↦ A.slot (.inr ⟨p,h⟩))
  let F (j : Fin (Fintype.card P)) : Finset (Fin n) := G (e.symm j)
  refine ⟨J.biUnion F,?_,?_⟩
  · have small (j) : (F j).card ≤ 3 := by
      apply le_trans card_image_le
      rw [card_univ,Fintype.card_fin]
      cases A.path (e.symm j) <;> simp [Path.length]
    apply card_biUnion_le.trans
    simpa [mul_comm] using sum_le_sum (s := J) (fun j _ ↦ small j)
  intro u v hu hv i hi
  obtain ⟨s,rfl⟩ := A.slot.surjective i
  rcases s with c | ⟨p,h⟩
  · simp
  have out : e p ∉ J := by
    intro hin
    apply hi
    apply mem_biUnion.mpr
    refine ⟨e p,hin,?_⟩
    simp only [F,Equiv.symm_apply_apply]
    exact mem_image.mpr ⟨h,mem_univ _,rfl⟩
  have same : u (e p) = v (e p) :=
    congrFun (hu.trans hv.symm) ⟨e p,mem_compl.mpr out⟩
  have heq : bits (P := P) u p = bits v p := by
    unfold e at same
    simp only [bits,same]
  rw [A.roundPerm_slot,A.roundPerm_slot,heq]

/-- A tested block needs only the integer buffers on one member of the pair.
All bits of the other member can vary freely. -/
theorem shields_of_room {C : Finset ℕ} {p : ℕ → Word n} (cp : Clique k C p)
    (plan : Plan (Fintype.card P)) (r : Round)
    (wide : ∀ J ∈ plan.blocks, Room k (3*J.card) C p x ∨ Room k (3*J.card) C p y) :
    Shields k C p x y plan (fun u ↦ A.roundPerm r (bits u)) := by
  classical
  intro J hj z
  obtain ⟨S,width,agree⟩ := covered A r J z
  let I := {u : Cube (Fintype.card P) 1 // ProjectionEntropy.restriction Jᶜ u = z}
  let T (u : I) := A.roundPerm r (bits u.val)
  let a : I := ⟨fun i ↦ if h : i ∈ Jᶜ then z ⟨i,h⟩ else 0,by
    funext i; simp [ProjectionEntropy.restriction,i.property]⟩
  have work (v : Word n) (room : Room k (3*J.card) C p v) :
      ∃ σ, ∀ u : I, ∀ i ∈ C, WordConflict k (rotate (T u) v) (rotate σ (p i)) :=
    envelope (fun u ↦ rotate (T u) v) (fun _ ↦ typeOf_rotate _ _) a S
      (fun u i hi ↦ congrArg v (agree _ _ u.property a.property i hi)) width room
  have cl (σ : Perm n) : Clique k C (fun i ↦ rotate σ (p i)) := by
    intro i hi j hj lt
    obtain ⟨ne,h,dist⟩ := cp i hi j hj lt
    exact ⟨fun eq ↦ ne ((rotate σ).injective eq),
      h.imp (fun le a ↦ le (σ a)) (fun ge a ↦ ge (σ a)),by rwa [rotate_distance]⟩
  rcases wide J hj with h|h
  · obtain ⟨σ,hσ⟩ := work x h
    exact ⟨_,cl σ,fun _ _ ↦ typeOf_rotate _ _,fun u hu i hi ↦ Or.inl (hσ ⟨u,hu⟩ i hi)⟩
  · obtain ⟨σ,hσ⟩ := work y h
    exact ⟨_,cl σ,fun _ _ ↦ typeOf_rotate _ _,fun u hu i hi ↦ Or.inr (hσ ⟨u,hu⟩ i hi)⟩

theorem pair_of_room {C : Finset ℕ} {p : ℕ → Word n} (cp : Clique k C p)
    (le : x ≤ y) (ne : x ≠ y)
    (plan : Plan (Fintype.card (PathRealization.Paths x y)))
    (fit : typeDistance x y + 2*(plan.s-1) ≤ k)
    {e : ℝ} (cheap : 2 * (plan.factor : ℝ) ≤ e * 2^typeDistance x y)
    (wide : ∀ J ∈ plan.blocks, Room k (3*J.card) C p x ∨ Room k (3*J.card) C p y) :
    Pair k C p x y e := by
  have count : Fintype.card (PathRealization.Paths x y) = typeDistance x y :=
    PathRealization.card_paths le
  refine Pair.masks (PathRealization.arrangement le) ne plan ?_ ?_
    (fun r ↦ shields_of_room _ cp plan r wide)
  · rwa [← count] at fit
  · rwa [← count] at cheap

end
end WeightedChains.DThree.RelativeOrbit
