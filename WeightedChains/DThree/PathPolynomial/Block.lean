import WeightedChains.DThree.PathPolynomial.Product

/-!
# A fractional block in 64 k² coordinates

Take a full path through the four constant words. On each ordered
embedding put weight 3/4 divided by the path polynomial evaluated at
the counts of the unused positions. Every word receives between 9/16
and 1, uniformly in the separation.
-/
namespace WeightedChains.DThree.PathPolynomial
open WeightedChains.Cube Eventual Finset
noncomputable section

private theorem endpoints {n : ℕ} {a b : Word n} (ab : a ≤ b)
    {S : Finset (Word n)} (h : IntervalPath a b S) : a ∈ S ∧ b ∈ S := by
  obtain ⟨x,hx,rx⟩ := h.ranks (rank a) le_rfl (rank_mono ab)
  obtain ⟨y,hy,ry⟩ := h.ranks (rank b) (rank_mono ab) le_rfl
  have ax : a = x := by
    by_contra ne
    exact (rank_strictMono (h.bounds _ hx).1 ne).ne rx.symm
  have yb : y = b := by
    by_contra ne
    exact (rank_strictMono (h.bounds _ hy).2 ne).ne ry
  exact ⟨ax ▸ hx,yb ▸ hy⟩

theorem path_through_constants (k : ℕ) :
    ∃ S : Finset (Word k), Test k S ∧ ∀ d : Digit, (fun _ ↦ d) ∈ S := by
  let a : Word k := fun _ ↦ 1
  let b : Word k := fun _ ↦ 2
  have ab : a ≤ b := fun _ ↦ (show (1:Fin 4) ≤ 2 by omega)
  obtain ⟨P,hp⟩ := interval_path ⊥ a bot_le
  obtain ⟨Q,hq⟩ := interval_path a b ab
  obtain ⟨R,hr⟩ := interval_path b ⊤ le_top
  refine ⟨P ∪ Q ∪ R,((hp.join hq bot_le ab).join hr bot_le le_top).full_test,fun d ↦ ?_⟩
  obtain ⟨p,q⟩ := endpoints bot_le hp
  obtain ⟨r,s⟩ := endpoints le_top hr
  fin_cases d
  · exact mem_union_left _ (mem_union_left _ p)
  · exact mem_union_left _ (mem_union_left _ q)
  · exact mem_union_right _ r
  · exact mem_union_right _ s

/-- At most l copies of a digit can be removed in l steps. The bounds
remain valid if there are too few copies, when the fee is zero. -/
theorem fee_bounds {l : ℕ} (u : Word l) (t lo hi : Counts) (w : Counts → ℝ)
    (lower : ∀ d, lo d ≤ t d - l) (upper : ∀ d, t d ≤ hi d)
    (L U : ℝ) (lp : 0 ≤ L) (up : 0 ≤ U)
    (bounds : ∀ v, (∀ d, lo d ≤ v d) → (∀ d, v d ≤ hi d) → L ≤ w v ∧ w v ≤ U) :
    monoWord lo u * L ≤ fee w u t ∧ fee w u t ≤ monoWord hi u * U := by
  induction l generalizing t with
  | zero =>
    simpa [monoWord,fee] using bounds t lower upper
  | succ l ih =>
    have low (d) : lo d ≤ drop t (u 0) d - l := by
      have := lower d
      unfold drop
      split <;> omega
    have high (d) : drop t (u 0) d ≤ hi d := (Nat.sub_le _ _).trans (upper d)
    let v : Word l := fun i ↦ u i.succ
    obtain ⟨a,b⟩ := ih v (drop t (u 0)) low high
    have step (c : Counts) : monoWord c u = c (u 0) * monoWord c v := Fin.prod_univ_succ _
    rw [step,step,fee,mul_assoc,mul_assoc]
    exact ⟨mul_le_mul (Nat.cast_le.mpr ((lower _).trans (Nat.sub_le _ _))) a
      (mul_nonneg (monoWord_nonneg _ _) lp) (Nat.cast_nonneg _),
      (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (upper _))
          (mul_nonneg (monoWord_nonneg _ _) up))⟩

def pathWeight {k : ℕ} (S : Finset (Word k)) (t : Counts) := 3/4 / poly S t

theorem fee_coverage {n k : ℕ} (hk : 2 ≤ k) (hn : 64*k^2 ≤ n)
    {S : Finset (Word k)} (test : Test k S) (all : ∀ d : Digit, (fun _ ↦ d) ∈ S)
    (x : Word n) : 9/16 ≤ pathFee S (pathWeight S) (typeOf x) ∧
      pathFee S (pathWeight S) (typeOf x) ≤ 1 := by
  let t := typeOf x
  let s := clip t k
  obtain ⟨pos,ratio⟩ := poly_clip hk hn test all x
  change 0 < poly S t at pos
  change 3/4 * poly S t ≤ poly S s at ratio
  let L := 3/4 / poly S t
  let U := 1 / poly S t
  have lp : 0 ≤ L := by unfold L; positivity
  have up : 0 ≤ U := by unfold U; positivity
  have bound (v) (low : ∀ d, s d ≤ v d) (high : ∀ d, v d ≤ t d) :
      L ≤ pathWeight S v ∧ pathWeight S v ≤ U := by
    have b := ratio.trans (poly_mono S low)
    have vp : 0 < poly S v := lt_of_lt_of_le (by positivity) b
    refine ⟨div_le_div_of_nonneg_left (by norm_num) vp (poly_mono S high),?_⟩
    rw [pathWeight,div_le_div_iff₀ vp pos,one_mul]
    exact b
  have one (u : Word k) := fee_bounds u t s t (pathWeight S) (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) L U lp up bound
  have low := sum_le_sum (s := S) fun u _ ↦ (one u).1
  have high := sum_le_sum (s := S) fun u _ ↦ (one u).2
  rw [←sum_mul] at low high
  constructor
  · apply le_trans _ low
    change 9/16 ≤ poly S s * L
    apply le_trans _ (mul_le_mul_of_nonneg_right ratio lp)
    unfold L
    field_simp
    norm_num
  · apply le_trans high
    change poly S t * U ≤ 1
    rw [show U = 1 / poly S t by rfl,mul_one_div,div_self pos.ne']

theorem block_exists {n k : ℕ} (hk : 2 ≤ k) (hn : 64*k^2 ≤ n) :
    Nonempty (FractionalBlock k n (7/16 : ℝ)) := by
  obtain ⟨S,test,all⟩ := path_through_constants k
  refine ⟨⟨fun x ↦ pathFee S (pathWeight S) (typeOf x),?_,?_,?_⟩⟩
  · intro x
    exact le_trans (by norm_num) (fee_coverage hk hn test all x).1
  · exact fun x ↦ (fee_coverage hk hn test all x).2
  · apply dual_pathFee (by nlinarith) test
    intro t
    exact div_nonneg (by norm_num) (sum_nonneg fun u _ ↦ monoWord_nonneg t u)

end
end WeightedChains.DThree.PathPolynomial
