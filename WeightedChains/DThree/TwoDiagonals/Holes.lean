import WeightedChains.DThree.TwoDiagonals.Faces
import WeightedChains.DThree.MiddleTails

/-! A central word reachable from a gap can be chosen on a complementary-pair slice. -/

namespace WeightedChains.DThree.TwoDiagonals
open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.Truncated Finset
noncomputable section

def Paired {n : ℕ} (x : Word n) := ∃ f : Face n, f.onWord x

private def positions {n : ℕ} (x : Word n) (a : Digit) := univ.filter fun i ↦ x i=a

private theorem pos_mem {n : ℕ} (x : Word n) (a : Digit) (i : Fin n) : i ∈ positions x a ↔ x i=a := by
  simp [positions]

private theorem counts {n : ℕ} (x : Word n) :
    typeOf x 0+typeOf x 1+typeOf x 2+typeOf x 3=n ∧
    typeOf x 1+2*typeOf x 2+3*typeOf x 3=rank x := by
  refine ⟨by simpa [Fin.sum_univ_four,add_assoc] using sum_typeOf x,?_⟩
  have digits (i : Fin n) : (x i).val = (if x i=1 then 1 else 0) +
      2*(if x i=2 then 1 else 0) + 3*(if x i=3 then 1 else 0) := by
    generalize x i = a
    fin_cases a <;> rfl
  simp only [rank,digits,sum_add_distrib,← mul_sum,typeOf,card_filter]

private theorem make_pair {n : ℕ} (x : Word n) {i j : Fin n} {a b : Digit}
    (e : x i=a) (h : x j=b) (s : a.val+b.val=3) : Paired x := by
  have ne : i ≠ j := by
    intro eq; have ab := e.symm.trans ((congrArg x eq).trans h)
    have := congrArg Fin.val ab; omega
  exact ⟨⟨i,j,ne,a,b,s⟩,e,h⟩

private theorem no_pair {n : ℕ} (x : Word n) (no : ¬ Paired x) {a b : Digit}
    (sum : a.val+b.val=3) : typeOf x a=0 ∨ typeOf x b=0 := by
  by_contra! h
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
  exact no (make_pair x (mem_filter.mp hi).2 (mem_filter.mp hj).2 sum)

private theorem picks {α : Type*} [DecidableEq α] {D Z : Finset α} {k : ℕ} (hk : 2 ≤ k)
    (count : 1 < Z.card) (non : D.Nonempty) (lim : D.card ≤ k)
    (full : D.card=k → (D ∩ Z).Nonempty) :
    ∃ i ∈ D, ∃ j ∈ Z, i ≠ j ∧ (j ∈ D ∨ D.card < k) := by
  rcases eq_or_lt_of_le lim with h | h
  · obtain ⟨j,hj⟩ := full h
    obtain ⟨i,hi,ne⟩ := exists_mem_ne (s := D) (by omega) j
    exact ⟨i,hi,j,(mem_inter.mp hj).2,ne,Or.inl (mem_inter.mp hj).1⟩
  · obtain ⟨i,hi⟩ := non
    obtain ⟨j,hj,ne⟩ := exists_mem_ne count i
    exact ⟨i,hi,j,hj,ne.symm,Or.inr h⟩

private theorem updated_rank {n : ℕ} (x : Word n) (i : Fin n) (a : Digit) :
    rank (Function.update x i a) + (x i).val = rank x + a.val := by
  have h (j : Fin n) : ((Function.update x i a) j).val + (if j=i then (x i).val else 0) =
      (x j).val + (if j=i then a.val else 0) := by
    by_cases e : j=i
    · subst j; simp [Nat.add_comm]
    · simp [e]
  simpa [rank,sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun j _ ↦ h j)

/-- Moving a unit between two coordinates of the reachable middle word
preserves its rank and keeps its distance within the budget. -/
private theorem move {n k : ℕ} {x y : Word n} (le : x ≤ y) (near : hammingDistance x y ≤ k)
    {i j : Fin n} (ic : i ∈ differingCoordinates x y) (ij : i ≠ j) (head : (y j).val < 3)
    (room : j ∈ differingCoordinates x y ∨ hammingDistance x y < k) :
    ∃ z : Word n, x ≤ z ∧ rank z=rank y ∧ hammingDistance x z ≤ k ∧
      (z i).val+1=(y i).val ∧ (z j).val=(y j).val+1 ∧ ∀ h, h ≠ i → h ≠ j → z h=y h := by
  have lt : (x i).val < (y i).val := lt_of_le_of_ne (le i) (fun e ↦ (mem_filter.mp ic).2 (Fin.ext e))
  let a : Digit := ⟨(y i).val-1,by have := (y i).isLt; omega⟩
  let b : Digit := ⟨(y j).val+1,by omega⟩
  let u := Function.update y i a
  let z := Function.update u j b
  have zi : z i=a := by simp [z,u,Function.update_of_ne ij]
  have zj : z j=b := by simp [z]
  have other (h) (ei : h ≠ i) (ej : h ≠ j) : z h=y h := by simp [z,u,Function.update_of_ne ei,Function.update_of_ne ej]
  have rz : rank z=rank y := by
    have hr := updated_rank y i a
    have hr' := updated_rank u j b
    have uj : u j=y j := Function.update_of_ne ij.symm _ _
    rw [uj] at hr'
    dsimp only [z,u,a,b] at *; omega
  have sub : differingCoordinates x z ⊆ insert j (differingCoordinates x y) := by
    intro h hh
    by_cases ej : h=j
    · simp [ej]
    · apply mem_insert_of_mem
      by_cases ei : h=i
      · simpa [ei] using ic
      · apply mem_filter.mpr
        exact ⟨mem_univ _,fun e ↦ (mem_filter.mp hh).2 (e.trans (other _ ei ej).symm)⟩
  have distance := card_le_card sub
  have count : hammingDistance x z ≤ k := by
    change (differingCoordinates x z).card ≤ k
    rcases room with h | h
    · rw [insert_eq_of_mem h] at distance; exact distance.trans near
    · have := card_insert_le j (differingCoordinates x y)
      change (differingCoordinates x y).card < k at h
      omega
  refine ⟨z,?_,rz,count,by rw [zi]; dsimp [a]; omega,by rw [zj],other⟩
  intro h
  by_cases ei : h=i
  · subst h; rw [zi]; change (x i).val ≤ (y i).val-1; omega
  by_cases ej : h=j
  · subst h; rw [zj]; exact (le j).trans (by change (y j).val ≤ (y j).val+1; omega)
  · rw [other _ ei ej]; exact le h

private theorem third {α : Type*} [DecidableEq α] {Z : Finset α} (many : 3 ≤ Z.card) (i j : α) :
    ∃ h ∈ Z, h ≠ i ∧ h ≠ j := by
  by_contra! no
  have sub : Z ⊆ {i,j} := by intro h hh; simp only [mem_insert,mem_singleton]; tauto
  have bound := card_le_card sub
  have two := card_insert_le i ({j} : Finset α)
  simp only [card_singleton] at two
  omega

/-- With two coordinates of room below `4 * k`, a reachable middle word
can be chosen to have a pair of digits summing to three. -/
theorem accessible_pair_of_room {n k : ℕ} {x y : Word n} (hk : 2 ≤ k) (hn : 5 ≤ n)
    (room : n+2 ≤ 4*k)
    (le : x ≤ y) (lt : rank x < rank y) (near : hammingDistance x y ≤ k)
    (lo : 3*n ≤ 2*rank y+1) (hi : 2*rank y ≤ 3*n+1) :
    ∃ z : Word n, x ≤ z ∧ rank z=rank y ∧ hammingDistance x z ≤ k ∧ Paired z := by
  by_cases good : Paired y
  · exact ⟨y,le,rfl,near,good⟩
  have extremes := no_pair y good (a := 0) (b := 3) rfl
  have middles := no_pair y good (a := 1) (b := 2) rfl
  obtain ⟨total,weight⟩ := counts y
  let D := differingCoordinates x y
  have non : D.Nonempty := by
    by_contra h
    have e : x=y := by
      funext i; by_contra ne
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
    rw [e] at lt; omega
  have absent {a : Digit} (h : typeOf y a=0) (v : Fin n) : y v ≠ a := fun e ↦ by
    have mem : v ∈ positions y a := (pos_mem ..).mpr e
    have pos := card_pos.mpr ⟨v,mem⟩
    change 0 < typeOf y a at pos
    omega
  have cases' : (typeOf y 1=0 ∧ typeOf y 3=0 ∧ 3 ≤ typeOf y 2) ∨
      (typeOf y 0=0 ∧ typeOf y 2=0 ∧ 3 ≤ typeOf y 1 ∧ typeOf y 3 < k) := by omega
  rcases cases' with ⟨one,three,many⟩ | ⟨zero,two,many,few⟩
  · let Z := positions y 2
    have on2 {i : Fin n} (hx : i ∈ D) : y i=2 := by
      have l := le i
      have ne := (mem_filter.mp hx).2
      have a := absent one i
      have b := absent three i
      apply Fin.ext
      have nl : (x i).val ≠ (y i).val := fun e ↦ ne (Fin.ext e)
      have h₁ : (y i).val ≠ 1 := fun e ↦ a (Fin.ext e)
      have h₃ : (y i).val ≠ 3 := fun e ↦ b (Fin.ext e)
      have h := (y i).isLt
      change (x i).val ≤ (y i).val at l
      change (y i).val=2; omega
    have cover (_ : D.card=k) : (D ∩ Z).Nonempty := by
      obtain ⟨i,hi⟩ := non
      exact ⟨i,mem_inter.mpr ⟨hi,(pos_mem ..).mpr (on2 hi)⟩⟩
    have mz : 3 ≤ Z.card := many
    obtain ⟨i,ic,j,jz,ij,room⟩ := picks hk (by omega : 1 < Z.card) non near cover
    have yj := (pos_mem ..).mp jz
    obtain ⟨z,xz,rz,dz,zi,_,rest⟩ := move le near ic ij (by rw [yj]; norm_num) room
    obtain ⟨h,hz,ei,ej⟩ := third mz i j
    refine ⟨z,xz,rz,dz,make_pair z (i := i) (j := h) (a := 1) (b := 2) ?_ ?_ rfl⟩
    · apply Fin.ext; rw [on2 ic] at zi; change (z i).val=1; change (z i).val+1=2 at zi; omega
    · exact (rest h ei ej).trans ((pos_mem ..).mp hz)
  · let Z := positions y 1
    have cover (h : D.card=k) : (D ∩ Z).Nonempty := by
      by_contra no
      have sub : D ⊆ positions y 3 := by
        intro i hi
        have ny : y i ≠ 1 := fun e ↦ no ⟨i,mem_inter.mpr ⟨hi,(pos_mem ..).mpr e⟩⟩
        have v₀ := absent zero i
        have v₂ := absent two i
        apply (pos_mem ..).mpr
        generalize he : y i=a at *
        fin_cases a <;> simp_all
      have c := card_le_card sub
      change D.card ≤ typeOf y 3 at c
      omega
    have mz : 3 ≤ Z.card := many
    obtain ⟨i,ic,j,jz,ij,room⟩ := picks hk (by omega : 1 < Z.card) non near cover
    have yj := (pos_mem ..).mp jz
    obtain ⟨z,xz,rz,dz,_,zj,rest⟩ := move le near ic ij (by rw [yj]; norm_num) room
    obtain ⟨h,hz,ei,ej⟩ := third mz i j
    refine ⟨z,xz,rz,dz,make_pair z (i := h) (j := j) (a := 1) (b := 2) ?_ ?_ rfl⟩
    · exact (rest h ei ej).trans ((pos_mem ..).mp hz)
    · apply Fin.ext; rw [yj] at zj; exact zj

theorem accessible_pair {n k : ℕ} {x y : Word n} (hk : 2 ≤ k) (hn : 5 ≤ n) (lim : n ≤ 2*k+2)
    (le : x ≤ y) (lt : rank x < rank y) (near : hammingDistance x y ≤ k)
    (lo : 3*n ≤ 2*rank y+1) (hi : 2*rank y ≤ 3*n+1) :
    ∃ z : Word n, x ≤ z ∧ rank z=rank y ∧ hammingDistance x z ≤ k ∧ Paired z :=
  accessible_pair_of_room hk hn (by omega) le lt near lo hi

end
end WeightedChains.DThree.TwoDiagonals
