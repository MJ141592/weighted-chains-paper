import WeightedChains.DThree.MiddleRigidity

/-! The two middle layers on the first open diagonal. -/

namespace WeightedChains.DThree.Diagonal

open WeightedChains.Cube Finset

abbrev Word (n : ℕ) := Cube n 3

noncomputable def missed {n : ℕ} (c : ℕ) (B : Finset (Word n)) : Finset (Word n × Word n) := by
  classical
  exact univ.filter fun p ↦ rank p.1 = c ∧ rank p.2 = c+1 ∧ p.1 ≤ p.2 ∧ p.1 ∉ B ∧ p.2 ∉ B

@[simp] theorem mem_missed {n c : ℕ} {B : Finset (Word n)} {x y : Word n} :
    (x,y) ∈ missed c B ↔ rank x = c ∧ rank y = c+1 ∧ x ≤ y ∧ x ∉ B ∧ y ∉ B := by
  classical
  simp [missed]

def atom {n : ℕ} (i : Fin n) : Word n := fun t ↦ if t = i then 1 else 0

def coatom {n : ℕ} (i : Fin n) : Word n := fun t ↦ if t = i then 2 else 3

private def oneAt {n : ℕ} (i t : Fin n) : ℕ := if t = i then 1 else 0

private theorem oneAt_le {n : ℕ} (i t : Fin n) : oneAt i t ≤ 1 := by
  simp [oneAt]; split <;> omega

private def lo {n : ℕ} (I : Finset (Fin n)) (i : Fin n) : Word n :=
  fun t ↦ if t ∈ I then 3 else atom i t

private def hi {n : ℕ} (I : Finset (Fin n)) (i j : Fin n) : Word n :=
  fun t ↦ if t ∈ I then 3 else
    ⟨oneAt i t + oneAt j t, by have := oneAt_le i t; have := oneAt_le j t; omega⟩

private theorem rankLo {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (h : i ∉ I) :
    rank (lo I i) = 3*I.card+1 := by
  have val (t) : ((lo I i t : Fin 4) : ℕ) = (if t ∈ I then 3 else 0) + oneAt i t := by
    by_cases hI : t ∈ I
    · have hti : t ≠ i := fun e ↦ h (e ▸ hI)
      simp [lo,oneAt,hI,hti]
    · simp [lo,atom,oneAt,hI,apply_ite Fin.val]
  simp [rank,val,sum_add_distrib,oneAt, Nat.mul_comm]

private theorem rankHi {n : ℕ} {I : Finset (Fin n)} {i j : Fin n} (hiI : i ∉ I) (hjI : j ∉ I) :
    rank (hi I i j) = 3*I.card+2 := by
  have val (t) : ((hi I i j t : Fin 4) : ℕ) =
      (if t ∈ I then 3 else 0) + (oneAt i t + oneAt j t) := by
    by_cases hI : t ∈ I
    · have hti : t ≠ i := fun e ↦ hiI (e ▸ hI)
      have htj : t ≠ j := fun e ↦ hjI (e ▸ hI)
      simp [hi,oneAt,hI,hti,htj]
    · simp [hi,hI]
  simp [rank,val,sum_add_distrib,oneAt,Nat.mul_comm]

private theorem lo_le_hi {n : ℕ} (I : Finset (Fin n)) (i j : Fin n) :
    lo I i ≤ hi I i j ∧ lo I j ≤ hi I i j := by
  constructor <;> intro t <;> by_cases ht : t ∈ I <;>
    by_cases ha : t = i <;> by_cases hb : t = j <;>
    simp_all [lo,hi,atom,oneAt,Fin.le_def]

private theorem threes {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    univ.filter (fun t ↦ lo I i t = 3) = I := by
  ext t
  by_cases h : t ∈ I <;> by_cases e : t = i <;> simp_all [lo,atom]

private theorem atom_excludes {n k : ℕ} {B : Finset (Word n)}
    (hB : KSeparated (B : Set (Word n)) k) {i : Fin n} (ha : atom i ∈ B)
    {I : Finset (Fin n)} (hI : I.card = k) (hk : 0 < k) (hiI : i ∉ I) : lo I i ∉ B := by
  intro hx
  have hl : atom i ≤ lo I i := by
    intro t
    by_cases ht : t ∈ I <;> by_cases e : t = i <;> simp_all [atom,lo]
  have har : rank (atom i) = 1 := by simp [rank,atom,apply_ite Fin.val]
  have hne : atom i ≠ lo I i := by
    intro he; have hh := congrArg rank he; rw [har,rankLo hiI,hI] at hh; omega
  have hsub : differingCoordinates (atom i) (lo I i) ⊆ I := by
    intro t ht
    by_contra hh
    exact (mem_filter.mp ht).2 (by simp [lo,hh])
  exact (hB ha hx hl hne).not_ge ((card_le_card hsub).trans hI.le)

private theorem coatom_excludes {n k : ℕ} (hn : n = 2*k+1) {B : Finset (Word n)}
    (hB : KSeparated (B : Set (Word n)) k) {j : Fin n} (ha : coatom j ∈ B)
    {I : Finset (Fin n)} (hI : I.card = k) (hk : 0 < k) (hjI : j ∉ I) : hi I j j ∉ B := by
  intro hx
  have hl : hi I j j ≤ coatom j := by
    intro t
    by_cases ht : t ∈ I <;> by_cases e : t = j <;> simp_all [hi,coatom,oneAt]
  have hd : differingCoordinates (hi I j j) (coatom j) = (insert j I)ᶜ := by
    ext t
    simp only [differingCoordinates,mem_filter,mem_univ,true_and,mem_compl,mem_insert]
    by_cases ht : t ∈ I <;> by_cases e : t = j <;> simp_all [hi,coatom,oneAt]
  have hdist : hammingDistance (hi I j j) (coatom j) = k := by
    rw [hammingDistance,hd,card_compl,card_insert_of_notMem hjI,hI,Fintype.card_fin,hn]
    omega
  have hne : hi I j j ≠ coatom j := by
    intro he; rw [he] at hdist
    simp [hammingDistance,differingCoordinates] at hdist
    omega
  exact (hB hx ha hl hne).ne hdist.symm

theorem excluded_edge_endpoint {n k c : ℕ} {B : Finset (Word n)}
    (hk : 0 < k) (hB : KSeparated (B : Set (Word n)) k) {x y : Word n}
    (hxy : x ≤ y) (hx : rank x = c) (hy : rank y = c+1) (hb : x ∈ B) : y ∉ B := by
  intro h
  have hh := distance_le_rank_sub hxy
  have hne : x ≠ y := fun e ↦ by rw [e,hy] at hx; omega
  have := hB hb h hxy hne
  omega

/-- An atom and a coatom force exponentially many distinct uncovered middle edges.
The coordinates of the two exceptional words may coincide. -/
theorem binomial_le_missed {n k : ℕ} (hn : n = 2*k+1) (hk : 0 < k)
    {B : Finset (Word n)} (hB : KSeparated (B : Set (Word n)) k)
    {i j : Fin n} (hat : atom i ∈ B) (hco : coatom j ∈ B) :
    (2*k-1).choose k ≤ (missed (3*k+1) B).card := by
  classical
  let U := (univ.erase i).erase j
  let T := U.powersetCard k
  let E := missed (3*k+1) B
  let recover (e : Word n × Word n) := univ.filter (fun t ↦ e.1 t = 3)
  have build (I) (hI : I ∈ T) : ∃ e ∈ E, recover e = I := by
    obtain ⟨hIU,hcard⟩ := mem_powersetCard.mp hI
    have hiI : i ∉ I := fun h ↦ (mem_erase.mp (mem_erase.mp (hIU h)).2).1 rfl
    have hjI : j ∉ I := fun h ↦ (mem_erase.mp (hIU h)).1 rfl
    have hp := atom_excludes hB hat hcard hk hiI
    have hz := coatom_excludes hn hB hco hcard hk hjI
    have rli := (rankLo hiI).trans (by rw [hcard])
    have rlj := (rankLo hjI).trans (by rw [hcard])
    have rh := (rankHi hiI hjI).trans (by rw [hcard])
    have rhj := (rankHi hjI hjI).trans (by rw [hcard])
    have hl := lo_le_hi I i j
    have hlj := lo_le_hi I j j
    by_cases hq : lo I j ∈ B
    · have hv := excluded_edge_endpoint hk hB hl.2 rlj (by omega : rank (hi I i j) = 3*k+1+1) hq
      exact ⟨(lo I i,hi I i j), mem_missed.mpr ⟨rli,by omega,hl.1,hp,hv⟩,threes I i⟩
    · exact ⟨(lo I j,hi I j j), mem_missed.mpr ⟨rlj,by omega,hlj.1,hq,hz⟩,threes I j⟩
  have sub : T ⊆ E.image recover := fun I h ↦ mem_image.mpr (build I h)
  have hU : n-2 ≤ U.card := by
    have a := pred_card_le_card_erase (s := univ) (a := i)
    have b := pred_card_le_card_erase (s := univ.erase i) (a := j)
    simp only [card_univ,Fintype.card_fin] at a
    dsimp [U]; omega
  calc
    (2*k-1).choose k ≤ U.card.choose k := Nat.choose_le_choose _ (by omega)
    _ = T.card := (card_powersetCard k U).symm
    _ ≤ (E.image recover).card := card_le_card sub
    _ ≤ E.card := card_image_le

end WeightedChains.DThree.Diagonal
