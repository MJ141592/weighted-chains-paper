import WeightedChains.DThree.SectionPhases

/-! The full-section rigidity threshold cannot be reduced beyond `2*k-1`.
On a single prefix digit, prescribe four strictly descending absolute suffix
ranks. They are entire residues in the suffix and form an antichain. -/
namespace WeightedChains.DThree.SectionPhases

open WeightedChains.Cube WeightedChains.DThree.Eventual Finset
noncomputable section
variable {k : ℕ}

private def level (k : ℕ) (x : Word 1) : ℕ := 3*k - 2*(x 0).val

private theorem level_le (k : ℕ) (x : Word 1) : level k x ≤ 3*k := Nat.sub_le ..

private theorem exact_level (hk : 2≤k) (x : Word 1) (y : Word (2*k-2)) :
    phase k y=(level k x : Phase k) ↔ rank y=level k x := by
  constructor
  · intro h
    have eq := (ZMod.natCast_eq_natCast_iff ..).mp h
    have lo : level k x < 3*k+1 := by have := level_le k x; omega
    have hi : rank y ≤ 3*(2*k-2) := by
      calc rank y ≤ rank (⊤ : Word (2*k-2)) := rank_mono le_top
           _ = _ := by simp [rank,Pi.top_apply,Nat.mul_comm]
    have xv := (x 0).isLt
    have cap : rank y < level k x + (3*k+1) := by unfold level; omega
    have same : rank y % (3*k+1)=level k x := by simpa [Nat.ModEq,Nat.mod_eq_of_lt lo] using eq
    by_cases low : rank y < 3*k+1
    · rwa [Nat.mod_eq_of_lt low] at same
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at same; omega
  · intro h; simp [phase,h]

private theorem realized_level (hk : 2≤k) (x : Word 1) :
    ∃ y : Word (2*k-2), rank y=level k x := by
  have lo : rank (⊥ : Word (2*k-2))=0 := sum_eq_zero fun _ _ ↦ rfl
  have hi : rank (⊤ : Word (2*k-2))=3*(2*k-2) := by simp [rank,Pi.top_apply,Nat.mul_comm]
  obtain ⟨y,_,_,hy⟩ := DThree.exists_at_offset (bot_le : (⊥ : Word (2*k-2))≤⊤) (level k x)
    (by rw [lo,hi]; have := level_le k x; omega)
  exact ⟨y,by simpa [lo] using hy⟩

/-- At suffix length `2*k-2`, a single prefix digit admits four full suffix
phases forming a separated family distinct from every whole-cube phase. -/
theorem exists_noncoherent_prescribed (hk : 2≤k) :
    ∃ f : Word 1 → Phase k,
      KSeparated (prescribed (b:=2*k-2) f : Set (Word (1+(2*k-2)))) k ∧
      ∀ r, prescribed (b:=2*k-2) f ≠ family (1+(2*k-2)) k r := by
  classical
  let f (x : Word 1) : Phase k := level k x
  let B := prescribed (b:=2*k-2) f
  let F := standard 1 (2*k-2)
  have trace (x : Word 1) (y : Word (2*k-2)) : F.equiv (x,y)∈B ↔ rank y=level k x :=
    (mem_prescribed f x y).trans (exact_level hk x y)
  refine ⟨f,?_,?_⟩
  · intro z w hz hw zw ne
    obtain ⟨⟨x,y⟩,rfl⟩ := F.equiv.surjective z
    obtain ⟨⟨q,v⟩,rfl⟩ := F.equiv.surjective w
    obtain ⟨xq,yv⟩ := (F.le_iff ..).mp zw
    have hxy := (trace x y).mp hz; have hqv := (trace q v).mp hw
    have le := rank_mono yv; rw [hxy,hqv] at le
    have eq : x=q := by
      have hv := (q 0).isLt; have lt : (x 0).val≤(q 0).val := xq 0
      unfold level at le
      funext i; have i0 : i=0 := Subsingleton.elim ..; subst i; apply Fin.ext; omega
    subst q
    have eqy : y=v := by by_contra no; have := rank_strictMono yv no; omega
    exact (ne (eqy ▸ rfl)).elim
  · intro r hB
    let x : Word 1 := fun _ ↦ 0
    let q : Word 1 := fun _ ↦ 1
    obtain ⟨y,ry⟩ := realized_level hk x
    obtain ⟨v,rv⟩ := realized_level hk q
    have h1 := (trace x y).mpr ry
    have h2 := (trace q v).mpr rv
    change F.equiv (x,y) ∈ prescribed f at h1
    change F.equiv (q,v) ∈ prescribed f at h2
    rw [hB,mem_family] at h1 h2
    have rankx : rank x=0 := by simp [rank,x]
    have rankq : rank q=1 := by simp [rank,q]
    have eq := (ZMod.natCast_eq_natCast_iff ..).mp (h1.trans h2.symm)
    rw [F.rank_eq,F.rank_eq,rankx,rankq,ry,rv] at eq
    have l0 : level k x=3*k := by simp [level,x]
    have l1 : level k q=3*k-2 := by simp [level,q]
    simp only [l0,l1,zero_add,Nat.ModEq] at eq
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
    omega

end
end WeightedChains.DThree.SectionPhases
