import Mathlib

/-! Exact finite incidence certificates. A row may repeat a type when distinct
vertices of its clique have the same coordinate counts. -/

namespace WeightedChains.DThree.Diagonal.FiniteCover

open Finset

structure Row (N : ℕ) where
  weight : ℕ
  vertices : List (Fin N)
deriving DecidableEq

def addVertices {N : ℕ} (w : ℕ) (a : Vector ℕ N) : List (Fin N) → Vector ℕ N
  | [] => a
  | v :: vs => addVertices w (a.set v (a[v.val]+w)) vs

def tally {N : ℕ} (a : Vector ℕ N) : List (Row N) → Vector ℕ N
  | [] => a
  | r :: rs => tally (addVertices r.weight a r.vertices) rs

def cost {N : ℕ} (rs : List (Row N)) : ℕ := (rs.map Row.weight).sum

def mass {N : ℕ} (rs : List (Row N)) (f : Fin N → ℕ) : ℕ :=
  (rs.map (fun r ↦ r.weight*(r.vertices.map f).sum)).sum

private theorem add_one {N : ℕ} (f : Fin N → ℕ) (a : Vector ℕ N) (v : Fin N) (w : ℕ) :
    ∑ i : Fin N, (a.set v (a[v.val]+w))[i.val]*f i =
      (∑ i : Fin N, a[i.val]*f i) + w*f v := by
  have he (i : Fin N) : (a.set v (a[v.val]+w))[i.val]*f i =
      a[i.val]*f i + if v=i then w*f v else 0 := by
    by_cases h : v = i
    · subst i; simp [Nat.add_mul]
    · have hv : v.val ≠ i.val := fun e ↦ h (Fin.ext e)
      simp [h,hv]
  rw [sum_congr rfl (fun i _ ↦ he i),sum_add_distrib]
  simp

private theorem add_vertices_sum {N : ℕ} (f : Fin N → ℕ) (w : ℕ)
    (vs : List (Fin N)) (a : Vector ℕ N) :
    ∑ i : Fin N, (addVertices w a vs)[i.val]*f i =
      (∑ i : Fin N, a[i.val]*f i) + w*(vs.map f).sum := by
  induction vs generalizing a with
  | nil => simp [addVertices]
  | cons v vs ih => rw [addVertices,ih,add_one]; simp [Nat.mul_add,Nat.add_assoc]

theorem tally_sum {N : ℕ} (f : Fin N → ℕ) (rs : List (Row N)) (a : Vector ℕ N) :
    ∑ i : Fin N, (tally a rs)[i.val]*f i = (∑ i : Fin N, a[i.val]*f i) + mass rs f := by
  induction rs generalizing a with
  | nil => simp [tally,mass]
  | cons r rs ih => simp only [tally,ih,add_vertices_sum,mass,List.map_cons,List.sum_cons]; omega

theorem tally_zero_sum {N : ℕ} (f : Fin N → ℕ) (rs : List (Row N)) :
    ∑ i : Fin N, (tally (Vector.replicate N 0) rs)[i.val]*f i = mass rs f := by
  simpa using tally_sum f rs (Vector.replicate N 0)

theorem population_sum {N M : ℕ} (key : Fin M → Fin N) (f : Fin N → ℕ) :
    (∑ i : Fin N, (tally (Vector.replicate N 0) [⟨1,(List.finRange M).map key⟩])[i.val]*f i) =
      ∑ v : Fin M, f (key v) := by
  rw [tally_zero_sum]
  simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul,List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rfl

theorem mass_le {N u : ℕ} (rs : List (Row N)) (f : Fin N → ℕ)
    (h : ∀ r ∈ rs, (r.vertices.map f).sum ≤ u) : mass rs f ≤ cost rs*u := by
  induction rs with
  | nil => simp [mass,cost]
  | cons r rs ih =>
    have a := Nat.mul_le_mul_left r.weight (h r (by simp))
    have b := ih (fun t ht ↦ h t (List.mem_cons_of_mem _ ht))
    simpa [mass,cost,Nat.add_mul] using Nat.add_le_add a b

theorem attained {N u : ℕ} (rs : List (Row N)) (f : Fin N → ℕ)
    (h : ∀ r ∈ rs, (r.vertices.map f).sum ≤ u) (he : mass rs f = cost rs*u) {r : Row N}
    (hr : r ∈ rs) (hp : 0 < r.weight) : (r.vertices.map f).sum = u := by
  induction rs with
  | nil => simp at hr
  | cons t ts ih =>
    have ht := h t (by simp)
    have hts := fun q hq ↦ h q (List.mem_cons_of_mem t hq)
    have rest := mass_le ts f hts
    have a := Nat.mul_le_mul_left t.weight ht
    change t.weight*(t.vertices.map f).sum + mass ts f = (t.weight+cost ts)*u at he
    rw [Nat.add_mul] at he
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (Nat.eq_of_mul_eq_mul_left hp (by omega))
    · exact ih hts (by omega) hr

end WeightedChains.DThree.Diagonal.FiniteCover
