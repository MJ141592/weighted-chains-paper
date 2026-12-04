import WeightedChains.DThree.BitCountConflict
import WeightedChains.DThree.Diagonal.Band
import WeightedChains.DThree.BitGridReplayDefs

/-!
# Counting and pricing the high- and low-bit grid

The two supports of a four-letter word are independent Boolean subsets. This
gives each cell its binomial product weight. Within a translated square the
local preimage of an independent set is an antichain of labelled words, so
the ordinary cube Lubell inequality certifies its normalized binomial prices.
-/

namespace WeightedChains.DThree.BitGrid

open WeightedChains.Cube WeightedChains.DThree.Eventual WeightedChains.DThree.HighDigits
  WeightedChains.DThree.BitCountConflict Finset

abbrev Cell := ℕ × ℕ

def grid (n : ℕ) : Finset Cell := range (n+1) ×ˢ range (n+1)

@[simp] theorem mem_grid (p : Cell) (n : ℕ) : p ∈ grid n ↔ InGrid n p := by
  simp [grid,InGrid]

attribute [local irreducible] grid

def weight (n : ℕ) (p : Cell) : ℕ := n.choose p.1 * n.choose p.2

/-- Count labelled words with an arbitrary weight on the two bit counts. -/
theorem sum_bits (n : ℕ) (f : Cell → ℕ) :
    (∑ x : Word n, f (bits x)) = ∑ p ∈ grid n, weight n p * f p := by
  have e (x : Word n) : bits x = (high x, rank x - 2*high x) := by
    rw [rank_eq]
    simp [bits]
  have h := bit_count n (fun r h ↦ f (h, r-2*h))
  change (∑ x : Word n, f (high x, rank x - 2*high x)) =
    ∑ u ∈ range (n+1), n.choose u *
      ∑ v ∈ range (n+1), n.choose v * f (v, (u+2*v)-2*v) at h
  simp_rw [e,h]
  simp only [grid,weight,sum_product,Nat.add_sub_cancel,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def words (n : ℕ) (S : Finset Cell) : Finset (Word n) :=
  univ.filter fun x ↦ bits x ∈ S

@[simp] theorem mem_words {n : ℕ} {S : Finset Cell} {x : Word n} :
    x ∈ words n S ↔ bits x ∈ S := by simp [words]

theorem card_words {n : ℕ} {S : Finset Cell} (hS : S ⊆ grid n) :
    (words n S).card = ∑ p ∈ S, weight n p := by
  rw [words, card_filter, sum_bits n (fun p ↦ if p ∈ S then 1 else 0)]
  simp [mul_ite, inter_eq_right.mpr hS]

theorem card_cell {n : ℕ} (p : Cell) (hp : InGrid n p) :
    (words n {p}).card = n.choose p.1 * n.choose p.2 := by
  rw [card_words (singleton_subset_iff.mpr ((mem_grid p n).mpr hp)), sum_singleton, weight]

def Independent (k : ℕ) (S : Finset Cell) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → Step k p q → p = q

theorem independent_iff {n k : ℕ} {S : Finset Cell} (hS : S ⊆ grid n) :
    Independent k S ↔ KSeparated (words n S : Set (Word n)) k := by
  have eq : (words n S : Set (Word n)) = {x | bits x ∈ (S : Set Cell)} := by ext; simp
  rw [eq,separated_iff]
  constructor
  · intro h p hp q hq _ _ step
    exact h hp hq step
  · intro h p hp q hq step
    exact h p hp q hq ((mem_grid p n).mp (hS hp)) ((mem_grid q n).mp (hS hq)) step

/-- Membership is constant on every fibre of the two bit counts. -/
def Determined {n : ℕ} (B : Finset (Word n)) : Prop :=
  ∀ ⦃x y⦄, bits x = bits y → (x ∈ B ↔ y ∈ B)

theorem words_image {n : ℕ} {B : Finset (Word n)} (hB : Determined B) :
    words n (B.image bits) = B := by
  ext x
  rw [mem_words, mem_image]
  exact ⟨fun ⟨y, hy, he⟩ ↦ (hB he).mp hy, fun hx ↦ ⟨x,hx,rfl⟩⟩

theorem image_subset (n : ℕ) (B : Finset (Word n)) : B.image bits ⊆ grid n := by
  intro p hp
  obtain ⟨x, _, rfl⟩ := mem_image.mp hp
  exact (mem_grid _ _).mpr (bits_inGrid x)

open BitGridReplay

/-- The grid points of a full ordinary rank class. -/
def residue (r : ℕ) : Finset Cell := (grid 121).filter fun p ↦ colour p.1 p.2 = r

@[simp] theorem mem_residue {p : Cell} {r : ℕ} :
    p ∈ residue r ↔ InGrid 121 p ∧ colour p.1 p.2 = r := by
  simp [residue]

theorem words_residue {r : ℕ} (hr : r < 34) :
    words 121 (residue r) = family 121 11 (r : Phase 11) := by
  ext x
  simp only [mem_words,mem_residue,bits_inGrid,true_and,mem_family,phase,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  change colour (bits x).1 (bits x).2 = r ↔ rank x % 34 = r % 34
  rw [rank_eq, Nat.mod_eq_of_lt hr]
  rfl

theorem residue_subset (r : ℕ) : residue r ⊆ grid 121 := filter_subset ..

/-- Integer normalization of the eleven-cube rank widths. -/
def WidthsCorrect : Prop := ∀ r : ℕ, r ≤ 33 →
  ((common / width r : ℕ) : ℝ) * Diagonal.size 11 r = common

def localMass (b : Cell) (S : Finset Cell) : ℕ :=
  ∑ q ∈ grid 11, if b+q ∈ S then localPrice q.1 q.2 else 0

private def localWords (b : Cell) (S : Finset Cell) : Finset (Word 11) :=
  univ.filter fun x ↦ b + bits x ∈ S

private theorem localMass_eq (b : Cell) (S : Finset Cell) :
    localMass b S = ∑ x ∈ localWords b S, common / width (rank x) := by
  rw [localWords, sum_filter]
  have h := sum_bits 11 (fun p ↦ if b+p ∈ S then common / width (2*p.1+p.2) else 0)
  simpa only [localMass,localPrice,weight,mul_ite,mul_zero,rank_eq] using h.symm

private theorem step_add {k : ℕ} {p q : Cell} (b : Cell) (h : Step k p q) :
    Step k (b+p) (b+q) := by
  obtain ⟨p₁,p₂⟩ := p
  obtain ⟨q₁,q₂⟩ := q
  obtain ⟨b₁,b₂⟩ := b
  simp only [Step, Prod.fst_add, Prod.snd_add] at *
  omega

private theorem local_antichain (b : Cell) {S : Finset Cell} (hi : Independent 11 S) :
    Diagonal.antichain (localWords b S) := by
  intro x hx y hy hxy
  have near : hammingDistance x y ≤ 11 := by
    unfold hammingDistance differingCoordinates
    exact (card_le_card (filter_subset ..)).trans_eq (by simp)
  have eq := hi (mem_filter.mp hx).2 (mem_filter.mp hy).2 (step_add b (step_of_words hxy near))
  have be := add_left_cancel eq
  by_contra ne
  apply (rank_strictMono hxy ne).ne
  rw [rank_eq x,rank_eq y,be]

/-- The local price of an independent set is at most the price of a whole path. -/
theorem local_bound (widths : WidthsCorrect) (b : Cell) {S : Finset Cell} (hi : Independent 11 S) :
    localMass b S ≤ common := by
  have normalized (x : Word 11) :
      ((common / width (rank x) : ℕ) : ℝ) = (common : ℝ) * (1 / Diagonal.size 11 (rank x)) := by
    have w := widths (rank x) (by have := rank_le x; omega)
    field_simp [(Diagonal.size_pos_of_word x).ne']
    exact w
  have h := mul_le_mul_of_nonneg_left (Diagonal.lym _ (local_antichain b hi)) (Nat.cast_nonneg common : (0:ℝ) ≤ common)
  rw [mul_one,mul_sum] at h
  simp_rw [← normalized] at h
  rw [localMass_eq]
  exact_mod_cast h

/-- Every full residue meets a translated eleven-square in one complete local rank. -/
theorem local_exact (widths : WidthsCorrect) {b : Cell} (hb : b ∈ grid 110)
    {r : ℕ} (hr : r < 34) : localMass b (residue r) = common := by
  let t := (r+34-(2*b.1+b.2)%34)%34
  have ht : t ≤ 33 := by dsimp [t]; omega
  have layer : localWords b (residue r) = rankLayer 11 t := by
    ext x
    have bound := rank_le x
    have hx := bits_inGrid x
    have origin := (mem_grid b 110).mp hb
    have inside : InGrid 121 (b+bits x) := by
      simp only [InGrid,Prod.fst_add,Prod.snd_add] at *
      omega
    simp only [localWords,mem_filter,mem_univ,true_and,mem_residue,inside,true_and,mem_rankLayer]
    have eq := rank_eq x
    simp only [colour,Prod.fst_add,Prod.snd_add,t]
    omega
  rw [localMass_eq,layer]
  have const (x : Word 11) (hx : x ∈ rankLayer 11 t) :
      common / width (rank x) = common / width t := by rw [mem_rankLayer.mp hx]
  rw [sum_congr rfl const,sum_const,smul_eq_mul,mul_comm]
  have norm := widths t ht
  rw [Diagonal.card_size] at norm
  exact_mod_cast norm

def BoxSupported (box : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b, 110 < a ∨ 110 < b → box a b = 0

private theorem translate_iff (a q p : Cell) :
    a + q = p ↔ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∧ a = p - q := by
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  omega

private theorem box_at (box : ℕ → ℕ → ℕ) (hs : BoxSupported box) (p : Cell) :
    boxPrice box p.1 p.2 = ∑ a ∈ grid 110, ∑ q ∈ grid 11,
      if a+q = p then box a.1 a.2 * localPrice q.1 q.2 else 0 := by
  rw [sum_comm]
  trans ∑ q ∈ grid 11, if q.1 ≤ p.1 ∧ q.2 ≤ p.2 then
    box (p.1-q.1) (p.2-q.2) * localPrice q.1 q.2 else 0
  · rw [grid,sum_product]; rfl
  apply sum_congr rfl
  intro q _
  rw [sum_eq_single (p-q)]
  · simp only [translate_iff,and_true,Prod.fst_sub,Prod.snd_sub]
  · intro a _ hne
    simp [translate_iff,hne]
  · intro out
    have e : box (p-q).1 (p-q).2 = 0 := hs _ _ (by
      rw [mem_grid] at out
      unfold InGrid at out
      omega)
    simp only [e,zero_mul,ite_self]

/-- Sum the box convolution in the opposite order, once for each box origin. -/
theorem box_sum (box : ℕ → ℕ → ℕ) (hs : BoxSupported box) (S : Finset Cell) :
    (∑ p ∈ S, boxPrice box p.1 p.2) =
      ∑ a ∈ grid 110, box a.1 a.2 * localMass a S := by
  simp_rw [box_at box hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm,localMass,mul_sum]
  apply sum_congr rfl
  intro q _
  simp only [sum_ite_eq,mul_ite,mul_zero]

def boxTotal (box : ℕ → ℕ → ℕ) : ℕ := ∑ a ∈ grid 110, box a.1 a.2 * common

theorem box_bound (widths : WidthsCorrect) (box : ℕ → ℕ → ℕ) (hs : BoxSupported box)
    {S : Finset Cell} (hi : Independent 11 S) : ∑ p ∈ S, boxPrice box p.1 p.2 ≤ boxTotal box := by
  rw [box_sum box hs]
  exact sum_le_sum fun a _ ↦ Nat.mul_le_mul_left _ (local_bound widths a hi)

theorem box_exact (widths : WidthsCorrect) (box : ℕ → ℕ → ℕ) (hs : BoxSupported box)
    {r : ℕ} (hr : r < 34) : ∑ p ∈ residue r, boxPrice box p.1 p.2 = boxTotal box := by
  rw [box_sum box hs]
  exact sum_congr rfl fun _ ha ↦ congrArg (_ * ·) (local_exact widths ha hr)

def EdgeSupported (edge : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ d h u, 0 < edge d h u ↔ validEdge d h u

private abbrev Edge := ℕ × Cell

private def edges : Finset Edge := range 3 ×ˢ grid 121

private def head (e : Edge) : Cell := target e.1 e.2.1 e.2.2

private def mass (edge : ℕ → ℕ → ℕ → ℕ) (e : Edge) : ℕ := edge e.1 e.2.1 e.2.2

private def mark (S : Finset Cell) (p : Cell) : ℕ := if p ∈ S then 1 else 0

private def endpoints (S : Finset Cell) (e : Edge) : ℕ := mark S e.2 + mark S (head e)

def edgeTotal (edge : ℕ → ℕ → ℕ → ℕ) : ℕ := ∑ e ∈ edges, mass edge e

theorem edge_geometry {d : ℕ} {p : Cell} (h : validEdge d p.1 p.2) :
    p ∈ residue 11 ∧ target d p.1 p.2 ∈ residue 12 ∧
      (Step 11 p (target d p.1 p.2) ∨ Step 11 (target d p.1 p.2) p) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨hi,hj,hc,hdir⟩ := h
  rcases hdir with ⟨rfl,hj'⟩ | ⟨rfl,hi',hj'⟩ | ⟨rfl,hi',hj'⟩ <;>
    simp [mem_residue,InGrid,target,Step,colour] at * <;> omega

private theorem zero_off_grid {edge : ℕ → ℕ → ℕ → ℕ} (hs : EdgeSupported edge)
    {d : ℕ} {p : Cell} (out : p ∉ grid 121) : edge d p.1 p.2 = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  have valid := (hs _ _ _).mp pos
  exact out ((mem_grid p 121).mpr ⟨valid.1,valid.2.1⟩)

private def back (d : ℕ) (p : Cell) : Cell :=
  if d = 0 then (p.1,p.2-1) else if d = 1 then (p.1-1,p.2+1) else (p.1+11,p.2+11)

private def receives (d : ℕ) (p : Cell) : Bool :=
  if d = 0 then Nat.blt 0 p.2 else if d = 1 then Nat.blt 0 p.1 else true

private theorem target_back {d : ℕ} {p : Cell} (guard : receives d p) :
    target d (back d p).1 (back d p).2 = p := by
  obtain ⟨i,j⟩ := p
  by_cases h0 : d = 0 <;> by_cases h1 : d = 1 <;>
    simp [back,receives,target,h0,h1] at * <;> omega

private theorem back_target {d : ℕ} {p : Cell} (h : validEdge d p.1 p.2) :
    back d (target d p.1 p.2) = p ∧ receives d (target d p.1 p.2) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨_,_,_,hdir⟩ := h
  rcases hdir with ⟨rfl,hj⟩ | ⟨rfl,hi,hj⟩ | ⟨rfl,hi,hj⟩ <;>
    simp [back,receives,target] <;> omega

private def incoming (edge : ℕ → ℕ → ℕ → ℕ) (d : ℕ) (p : Cell) : ℕ :=
  if receives d p then edge d (back d p).1 (back d p).2 else 0

private theorem incoming_eq (edge : ℕ → ℕ → ℕ → ℕ) (hs : EdgeSupported edge) (d : ℕ) (p : Cell) :
    incoming edge d p = ∑ a ∈ grid 121,
      if target d a.1 a.2 = p then edge d a.1 a.2 else 0 := by
  rw [sum_eq_single (back d p)]
  · unfold incoming
    by_cases guard : receives d p
    · rw [if_pos guard, if_pos (target_back guard)]
    · rw [if_neg guard]
      split_ifs with equal
      · symm
        apply Nat.eq_zero_of_not_pos
        intro pos
        exact guard (equal ▸ (back_target (p := back d p) ((hs _ _ _).mp pos)).2)
      · rfl
  · intro a _ ne
    split_ifs with equal
    · apply Nat.eq_zero_of_not_pos
      intro pos
      exact ne ((back_target (p := a) ((hs _ _ _).mp pos)).1.symm.trans (congrArg (back d) equal))
    · rfl
  · intro out
    simp only [zero_off_grid hs out,ite_self]

private theorem incident_at (edge : ℕ → ℕ → ℕ → ℕ) (hs : EdgeSupported edge)
    {p : Cell} (hp : p ∈ grid 121) :
    incident edge p.1 p.2 = ∑ e ∈ edges,
      ((if e.2 = p then mass edge e else 0) + (if head e = p then mass edge e else 0)) := by
  rw [edges,sum_product]
  have per (d : ℕ) : (∑ a ∈ grid 121,
      ((if a = p then edge d a.1 a.2 else 0) +
       (if target d a.1 a.2 = p then edge d a.1 a.2 else 0))) =
      edge d p.1 p.2 + incoming edge d p := by
    rw [sum_add_distrib, sum_ite_eq',if_pos hp,← incoming_eq edge hs]
  trans ∑ d ∈ range 3, (edge d p.1 p.2 + incoming edge d p)
  · simp [incident,sum_range_succ,incoming,back,receives]
    omega
  · exact sum_congr rfl fun d _ ↦ (per d).symm

/-- The node incidence sum counts the two selected endpoints of each edge. -/
private theorem incident_sum (edge : ℕ → ℕ → ℕ → ℕ) (hs : EdgeSupported edge) {S : Finset Cell}
    (hg : S ⊆ grid 121) :
    (∑ p ∈ S, incident edge p.1 p.2) = ∑ e ∈ edges, mass edge e * endpoints S e := by
  rw [sum_congr rfl (fun p hp ↦ incident_at edge hs (hg hp)),sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]
  simp [endpoints,mark,mul_add,mul_ite]

private theorem edge_le {edge : ℕ → ℕ → ℕ → ℕ} (hs : EdgeSupported edge)
    {S : Finset Cell} (hi : Independent 11 S) (e : Edge) :
    mass edge e * endpoints S e ≤ mass edge e := by
  by_cases pos : 0 < mass edge e
  · obtain ⟨start,finish,step⟩ := edge_geometry (p := e.2) ((hs _ _ _).mp pos)
    have diff : e.2 ≠ head e := by
      intro eq
      have a := (mem_residue.mp start).2
      have b := (mem_residue.mp finish).2
      change colour (head e).1 (head e).2 = 12 at b
      rw [eq] at a
      omega
    have apart (h : e.2 ∈ S) (h' : head e ∈ S) : False := by
      rcases step with forward | backward
      · exact diff (hi h h' forward)
      · exact diff (hi h' h backward).symm
    by_cases a : e.2 ∈ S <;> by_cases b : head e ∈ S <;>
      simp_all [endpoints,mark]
  · simp [Nat.eq_zero_of_not_pos pos]

theorem edge_bound {edge : ℕ → ℕ → ℕ → ℕ} (hs : EdgeSupported edge) {S : Finset Cell}
    (hg : S ⊆ grid 121) (hi : Independent 11 S) :
    ∑ p ∈ S, incident edge p.1 p.2 ≤ edgeTotal edge := by
  rw [incident_sum edge hs hg]
  exact sum_le_sum fun e _ ↦ edge_le hs hi e

theorem edge_exact {edge : ℕ → ℕ → ℕ → ℕ} (hs : EdgeSupported edge)
    {r : ℕ} (hr : r = 11 ∨ r = 12) : ∑ p ∈ residue r, incident edge p.1 p.2 = edgeTotal edge := by
  rw [incident_sum edge hs (residue_subset r)]
  apply sum_congr rfl
  intro e _
  by_cases pos : 0 < mass edge e
  · obtain ⟨a,b,_⟩ := edge_geometry (p := e.2) ((hs _ _ _).mp pos)
    change head e ∈ residue 12 at b
    have c := mem_residue.mp a
    have c' := mem_residue.mp b
    rcases hr with rfl | rfl <;> simp [endpoints,mark,mem_residue,c,c']
  · simp [Nat.eq_zero_of_not_pos pos]

/-- Saturating all edge prices selects exactly one endpoint of every valid edge. -/
theorem edge_toggle {edge : ℕ → ℕ → ℕ → ℕ} (hs : EdgeSupported edge) {S : Finset Cell}
    (hg : S ⊆ grid 121) (hi : Independent 11 S)
    (tight : ∑ p ∈ S, incident edge p.1 p.2 = edgeTotal edge)
    {d h u : ℕ} (v : validEdge d h u) : ((h,u) ∈ S ↔ target d h u ∉ S) := by
  let e : Edge := (d,(h,u))
  have he : e ∈ edges := by
    rw [edges,mem_product]
    refine ⟨mem_range.mpr ?_, (mem_grid (h,u) 121).mpr ⟨v.1,v.2.1⟩⟩
    change d < 3
    rcases v.2.2.2 with ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> norm_num
  rw [incident_sum edge hs hg] at tight
  have eq := (sum_eq_sum_iff_of_le (fun t _ ↦ edge_le hs hi t)).mp tight e he
  have pos : 0 < mass edge e := (hs d h u).mpr v
  have one : endpoints S e = 1 :=
    Nat.eq_of_mul_eq_mul_left pos (eq.trans (Nat.mul_one _).symm)
  by_cases a : (h,u) ∈ S <;> by_cases b : target d h u ∈ S <;>
    simp_all [e,head,endpoints,mark]

/-- Induction along the connected central edge graph, rooted in the lower residue. -/
def CentralInduction : Prop := ∀ (P : Cell → Prop), P (0,11) →
  (∀ d h u, validEdge d h u → (P (h,u) ↔ P (target d h u))) →
  ∀ h u, h ≤ 121 → u ≤ 121 → central h u → P (h,u)

private theorem classify (connected : CentralInduction) {S : Finset Cell}
    (hg : S ⊆ grid 121) (support : ∀ p ∈ S, central p.1 p.2)
    (toggle : ∀ d h u, validEdge d h u → ((h,u) ∈ S ↔ target d h u ∉ S)) :
    S = residue 11 ∨ S = residue 12 := by
  let r : ℕ := if (0,11) ∈ S then 11 else 12
  have hr : r = 11 ∨ r = 12 := by dsimp [r]; split <;> simp
  let P (p : Cell) := p ∈ S ↔ colour p.1 p.2 = r
  have start : P (0,11) := by
    by_cases h : (0,11) ∈ S <;> simp [P,r,h,colour]
  have along (d h u : ℕ) (v : validEdge d h u) : P (h,u) ↔ P (target d h u) := by
    have a := ((mem_residue.mp (edge_geometry (p := (h,u)) v).1).2)
    have b := ((mem_residue.mp (edge_geometry (p := (h,u)) v).2.1).2)
    have flip := toggle d h u v
    dsimp only [P]
    change colour h u = 11 at a
    rw [a,b]
    rcases hr with h | h <;> rw [h] <;> norm_num <;> tauto
  have eq : S = residue r := by
    ext ⟨h,u⟩
    rw [mem_residue]
    constructor
    · intro inS
      have g := (mem_grid (h,u) 121).mp (hg inS)
      exact ⟨g,(connected P start along h u g.1 g.2 (support _ inS)).mp inS⟩
    · rintro ⟨g,c⟩
      have hc : central h u := hr.elim (fun e ↦ Or.inl (c.trans e)) (fun e ↦ Or.inr (c.trans e))
      exact (connected P start along h u g.1 g.2 hc).mpr c
  exact hr.elim (fun h ↦ Or.inl (eq.trans (congrArg residue h)))
    (fun h ↦ Or.inr (eq.trans (congrArg residue h)))

/-- Weak duality and its equality case, before substituting the numerical witness. -/
theorem of_certificate (widths : WidthsCorrect) (connected : CentralInduction)
    {box : ℕ → ℕ → ℕ} {edge : ℕ → ℕ → ℕ → ℕ} (hs : BoxSupported box) (he : EdgeSupported edge)
    (scored : Scored box edge) {S : Finset Cell} (hg : S ⊆ grid 121) (hi : Independent 11 S) :
    (∑ p ∈ S, weight 121 p) ≤ ∑ p ∈ residue 11, weight 121 p ∧
      ((∑ p ∈ S, weight 121 p) = ∑ p ∈ residue 11, weight 121 p →
        S = residue 11 ∨ S = residue 12) := by
  let cover (p : Cell) := boxPrice box p.1 p.2 + incident edge p.1 p.2
  let total := boxTotal box + edgeTotal edge
  have bounds {p : Cell} (g : p ∈ grid 121) :
      scale * weight 121 p ≤ cover p ∧ (scale * weight 121 p = cover p → central p.1 p.2) := by
    have v := (mem_grid p 121).mp g
    have a := scored p.1 v.1 p.2 v.2
    by_cases c : central p.1 p.2
    · rw [if_pos c] at a
      exact ⟨a.le,fun _ ↦ c⟩
    · rw [if_neg c] at a
      exact ⟨a.le,fun z ↦ (a.ne z).elim⟩
  have opt : scale * (∑ p ∈ residue 11, weight 121 p) = total := by
    rw [mul_sum]
    calc
      _ = ∑ p ∈ residue 11, cover p := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨g,c⟩ := mem_residue.mp hp
        have a := scored p.1 g.1 p.2 g.2
        have hc : central p.1 p.2 := Or.inl c
        rwa [if_pos hc] at a
      _ = total := by
        simp only [cover,total,sum_add_distrib,box_exact widths box hs (r := 11) (by norm_num),
          edge_exact he (r := 11) (Or.inl rfl)]
  have under (p : Cell) (hp : p ∈ S) := (bounds (hg hp)).1
  have lower := sum_le_sum under
  have b := box_bound widths box hs hi
  have e := edge_bound he hg hi
  have split : (∑ p ∈ S, cover p) =
      (∑ p ∈ S, boxPrice box p.1 p.2) + ∑ p ∈ S, incident edge p.1 p.2 := sum_add_distrib
  have upper : (∑ p ∈ S, cover p) ≤ total := split ▸ add_le_add b e
  have scaled := (lower.trans upper).trans_eq opt.symm
  rw [← mul_sum] at scaled
  refine ⟨Nat.le_of_mul_le_mul_left scaled (by norm_num [scale,common] : 0 < scale), ?_⟩
  intro equal
  have tight : (∑ p ∈ S, scale * weight 121 p) = total := by rw [← mul_sum,equal,opt]
  have point := (sum_eq_sum_iff_of_le under).mp (le_antisymm lower (upper.trans_eq tight.symm))
  have et : (∑ p ∈ S, incident edge p.1 p.2) = edgeTotal edge := by
    dsimp only [total] at tight
    omega
  exact classify connected hg (fun p hp ↦ (bounds (hg hp)).2 (point p hp))
    (fun _ _ _ ↦ edge_toggle he hg hi et)

end WeightedChains.DThree.BitGrid
