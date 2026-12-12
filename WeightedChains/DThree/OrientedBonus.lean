import WeightedChains.DThree.SquareCuts
import WeightedChains.DThree.SparseCharge

/-!
# The original background bonus at a single peak

For a word with zero bonus every digit present in the chosen alphabet
must have a peak among its three completions. Away from the peaks this
forces one digit to be absent. An adjacent digit ratio then gives a
large family of edits into either peak. At a single peak this proves
uniqueness without any signed changes of the long transport.
-/
namespace WeightedChains.DThree.SquareCover
open WeightedChains.Cube Eventual Finset SparseCharge
noncomputable section
variable {n k : ℕ}

def Eligible (x : Word n) (a : Fin 3) : Prop := 0 < typeOf x (digit (side x) a)

private theorem present (hn : 0 < n) (x : Word n) : ∃ a, Eligible x a := by
  by_contra! h
  have z (a) : typeOf x (digit (side x) a) = 0 := Nat.eq_zero_of_not_pos (h a)
  have a := z 0
  have b := z 1
  have c := z 2
  have total := sum_typeOf x
  rw [Fin.sum_univ_four] at total
  by_cases ori : typeOf x 0 ≤ typeOf x 3
  · rw [show side x = 1 by simp [side,ori]] at a b c
    change typeOf x 1 = 0 at a
    change typeOf x 2 = 0 at b
    change typeOf x 3 = 0 at c
    omega
  · rw [show side x = 0 by simp [side,ori]] at a b c
    change typeOf x 0 = 0 at a
    change typeOf x 1 = 0 at b
    change typeOf x 2 = 0 at c
    omega

private theorem down_ratio (x : Word n) (hn : 10000 ≤ n) (d : ℕ) (hd : d ≤ 3)
    (absent : ¬ Eligible x 0) :
    ∃ i : Fin 3, 16 * (typeOf x i.castSucc + d) ≤ typeOf x i.succ + 1 - d := by
  by_contra! h
  have b := h 1
  have c := h 2
  change typeOf x 2 + 1 - d < 16 * (typeOf x 1 + d) at b
  change typeOf x 3 + 1 - d < 16 * (typeOf x 2 + d) at c
  have total := sum_typeOf x
  rw [Fin.sum_univ_four] at total
  unfold Eligible side at absent
  split at absent
  · change ¬0 < typeOf x 1 at absent
    omega
  · change ¬0 < typeOf x 0 at absent
    omega

private theorem up_ratio (x : Word n) (hn : 10000 ≤ n) (d : ℕ) (hd : d ≤ 3)
    (absent : ¬ Eligible x 2) :
    ∃ i : Fin 3, 16 * (typeOf x i.succ + d) ≤ typeOf x i.castSucc + 1 - d := by
  by_contra! h
  have a := h 0
  have b := h 1
  change typeOf x 0 + 1 - d < 16 * (typeOf x 1 + d) at a
  change typeOf x 1 + 1 - d < 16 * (typeOf x 2 + d) at b
  have total := sum_typeOf x
  rw [Fin.sum_univ_four] at total
  unfold Eligible side at absent
  split at absent
  · have c := h 2
    change typeOf x 2 + 1 - d < 16 * (typeOf x 3 + d) at c
    change ¬0 < typeOf x 3 at absent
    omega
  · change ¬0 < typeOf x 2 at absent
    omega

/-- Write the phase as an integer displacement from the lower peak.
All witnesses give the same displacement in the interval [-2,3]. -/
private theorem displacement (hk : 3 ≤ k) (x : Word n) (hn : 0 < n)
    (touch : ∀ a : Fin 3, Eligible x a →
      ∃ j : Fin 3, Peak n (phase k x - (a.val:Phase k) + (j.val:Phase k))) :
    let p := lowerMiddleRank n 3
    let g := upperMiddleRank n 3 - p
    ∃ u : ℤ, -2 ≤ u ∧ u ≤ 3 ∧ phase k x = (p:Phase k) + (u:Phase k) ∧
      (Eligible x 0 → u ≤ g) ∧ (Eligible x 2 → 0 ≤ u) := by
  intro p g
  have small : g ≤ 1 := by unfold g p upperMiddleRank lowerMiddleRank; omega
  have eq : upperMiddleRank n 3 = p+g := by unfold g p upperMiddleRank lowerMiddleRank; omega
  have near (a : Fin 3) (ha : Eligible x a) :
      ∃ u : ℤ, (a.val:ℤ)-2 ≤ u ∧ u ≤ a.val+(g:ℤ) ∧ phase k x = (p:Phase k) + (u:Phase k) := by
    obtain ⟨j,hj⟩ := touch a ha
    rcases hj with h|h
    · refine ⟨(a.val:ℤ)-j.val,by omega,by omega,?_⟩
      push_cast
      unfold p
      linear_combination h
    · rw [eq,Nat.cast_add] at h
      refine ⟨(a.val:ℤ)-j.val+g,by omega,by omega,?_⟩
      push_cast
      linear_combination h
  obtain ⟨a,ha⟩ := present hn x
  obtain ⟨u,lo,hi,hu⟩ := near a ha
  have unique (b : Fin 3) (hb : Eligible x b) :
      (b.val:ℤ)-2 ≤ u ∧ u ≤ b.val+(g:ℤ) := by
    obtain ⟨v,vl,vh,hv⟩ := near b hb
    have diff : ((u-v:ℤ):Phase k) = 0 := by rw [Int.cast_sub]; linear_combination hv - hu
    have zero := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp diff)
      (by rw [abs_lt]; omega)
    omega
  refine ⟨u,by omega,by omega,hu,fun h ↦ ?_,fun h ↦ ?_⟩
  · simpa using (unique 0 h).2
  · simpa using (unique 2 h).1

theorem steep_of_touch (hk : 3 ≤ k) (hn : 10000 ≤ n) (x : Word n)
    (off : ¬ Peak n (phase k x))
    (touch : ∀ a : Fin 3, Eligible x a →
      ∃ j : Fin 3, Peak n (phase k x - (a.val:Phase k) + (j.val:Phase k)))
    (r : Phase k) (peak : Peak n r) : Steep r x := by
  let p := lowerMiddleRank n 3
  let g := upperMiddleRank n 3 - p
  have small : g ≤ 1 := by unfold g p upperMiddleRank lowerMiddleRank; omega
  have eq : upperMiddleRank n 3 = p+g := by unfold g p upperMiddleRank lowerMiddleRank; omega
  obtain ⟨u,lo,hi,hu,l,h⟩ := displacement hk x (by omega) touch
  have left : u ≠ 0 := fun e ↦ off (Or.inl (by simpa [e] using hu))
  have right : u ≠ g := by
    intro e
    apply off
    right
    rw [hu,e,eq,Int.cast_natCast,Nat.cast_add]
  obtain ⟨v,sv,rv⟩ : ∃ v : ℕ, v ≤ g ∧ r = (p:Phase k) + (v:Phase k) := by
    rcases peak with h|h
    · exact ⟨0,by omega,by simpa [p]⟩
    · exact ⟨g,le_rfl,by rw [h,eq,Nat.cast_add]⟩
  change phase k x = (p:Phase k) + (u:Phase k) at hu
  change Eligible x 0 → u ≤ g at l
  have val (z : ℤ) (hz : 0 ≤ z) (sz : z ≤ 3) : (z:Phase k).val ≤ 3 := by
    rw [←Int.toNat_of_nonneg hz,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega
  rcases (show u < 0 ∨ (g:ℤ) < u by omega) with low|high
  · have e : r - phase k x = (((v:ℤ)-u:ℤ):Phase k) := by
      rw [rv,hu,Int.cast_sub,Int.cast_natCast]; ring
    have short : (r - phase k x).val ≤ 3 := by rw [e]; exact val _ (by omega) (by omega)
    exact Or.inr ⟨short.trans hk,up_ratio x hn _ short (fun a ↦ low.not_ge (h a))⟩
  · have e : phase k x - r = ((u-(v:ℤ):ℤ):Phase k) := by
      rw [rv,hu,Int.cast_sub,Int.cast_natCast]; ring
    have short : (phase k x - r).val ≤ 3 := by rw [e]; exact val _ (by omega) (by omega)
    exact Or.inl ⟨short.trans hk,down_ratio x hn _ short (fun a ↦ high.not_ge (l a))⟩

end
end WeightedChains.DThree.SquareCover
