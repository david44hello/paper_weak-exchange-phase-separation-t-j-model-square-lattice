-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxArea
public import SquareTJ.Large31JumpSinglet
public import SquareTJ.Large31JumpCross
public import SquareTJ.Large31NoiseBond
public import SquareTJ.Large31JumpNoiseSum
public import SquareTJ.GainBroad
public import WeakExchange.FlexBonds
import all WeakExchange.FlexBonds
import all SquareTJ.Large31NoiseBond
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce
import Mathlib

/-!
# Wall-crossing, singlet, noise, and fixed-position error bounds (`SquareTJ.Large31FluxWall`)

Provides all area-threshold (`|B_I| ≤ κ² l²`, `κ ≤ 1/8`) wall-term bounds needed for `(T5)`
and the `Behind = false` term of `endJ`:
- `WeakWallArea`, `singlet_identity_area`, `sitePairs_shift_sum`, `singWall_sum`
- `CalmBond`, `noise_bond_area`, `noiseBondArea_sum`
- `pairAt_pos_sum`, `noiseAt_pos_sum`, `dipAt_pos_sum`
- `broadShift_sum`, `freeShift_pos_sum` (for `cross_path` with `addFlip`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory Finset
open scoped BigOperators ComplexConjugate

/-! ### Area-threshold weak wall & singlet bound -/

section SingletArea

variable [Mesh] {L : ℕ} [NeZero L]

/-- Two cells `I, I'` are `QuietArea` and have angle at most `κ²`. -/
def WeakWallArea (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (I I' : T2 L) : Prop :=
  QuietArea κ l v Y ω I ∧ QuietArea κ l v Y ω I' ∧ cellAngle ω I I' ≤ κ ^ 2

omit [NeZero L] in
lemma weakWallArea_of_regCell {r l : ℕ} {κ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} {I I' : T2 L}
    (h1 : RegCell r l v Y ω κ I) (h2 : RegCell r l v Y ω κ I') (ha : cellAngle ω I I' ≤ κ ^ 2) :
    WeakWallArea κ l v Y ω I I' :=
  ⟨regCell_imp_quietArea h1, regCell_imp_quietArea h2, ha⟩

lemma measurable_weakWallArea (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (I I' : T2 L) :
    MeasurableSet {ω : T2 L → Label (T2 L) | WeakWallArea κ l v Y ω I I'} := by
  unfold WeakWallArea QuietArea cellAngle
  exact ((measurable_const_event _).inter
    (measurable_label_set I fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2)).inter
    (((measurable_const_event _).inter
      (measurable_label_set I' fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2)).inter
      (measurableSet_le (measurable_angle_labels I I') measurable_const))

open Classical in
/-- Pointwise comparison to `SmallPair` under `WeakWallArea` with `κ ≤ 1/8`. -/
lemma singlet_pointwise_area (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (s s' z : T2 L) (A A' : Finset (T2 L))
    (hl : 5 ≤ l) (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hc : cellIdx l v s ≠ cellIdx l v s')
    (hA : insert s A = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s))
    (hA' : insert s' A' = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s'))
    (hmA : l ^ 2 - 2 ≤ A.card) (hmA' : l ^ 2 - 2 ≤ A'.card) (ω : T2 L → Label (T2 L)) :
    (if WeakWallArea κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then
      ‖singR l v Y g ω s s' z‖ ^ 2 else 0) ≤
    if SmallPair A A' κ (ω (cellIdx l v s)) (ω (cellIdx l v s')) then ‖singR l v Y g ω s s' z‖ ^ 2 else 0 := by
  have hl2 : 25 ≤ l ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hl 2)
  have hR0 (h : ∀ σ, HubbardPlane.singVec A A' s s' (ω (cellIdx l v s)) (ω (cellIdx l v s')) σ = 0) :
      ‖singR l v Y g ω s s' z‖ ^ 2 = 0 := by
    have h1 : singR l v Y g ω s s' z = 0 := by
      rw [singR_eq l v Y g ω s s' z A A' hc hA hA']
      refine sum_eq_zero fun σ _ => ?_
      rw [h σ, zero_mul, map_zero, zero_mul]
    rw [h1, norm_zero, zero_pow two_ne_zero]
  generalize hr : ‖singR l v Y g ω s s' z‖ ^ 2 = r at hR0 ⊢
  have hr0 : 0 ≤ r := hr ▸ sq_nonneg _
  by_cases hω : WeakWallArea κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧ ¬Flipped l v ω s ∧ ¬Flipped l v ω s'
  swap
  · rw [ite_eq_right hω]; split_ifs <;> linarith
  rw [ite_eq_left hω]
  obtain ⟨⟨⟨-, hB⟩, ⟨-, hB'⟩, hang⟩, hf, hf'⟩ := hω
  have hfew (B : Finset (T2 L)) (hb : (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2) : 8 * B.card ≤ l ^ 2 - 2 := by
    have h1 : κ ^ 2 ≤ 1 / 64 := by nlinarith
    have hl2r : (25 : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast hl2
    have h2 : (8 * B.card + 2 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    have h3 : 8 * B.card + 2 ≤ l ^ 2 := by exact_mod_cast h2
    omega
  by_cases h1 : (ω (cellIdx l v s)).2 ⊆ A
  · by_cases h2 : (ω (cellIdx l v s')).2 ⊆ A'
    · rw [ite_eq_left (show SmallPair A A' κ _ _ from ⟨h1, h2, (hfew _ hB).trans hmA, (hfew _ hB').trans hmA', hang⟩)]
    · have h3 : ¬(ω (cellIdx l v s')).2 ⊆ insert s' A' := fun h => h2 fun w hw =>
        (mem_insert.mp (h hw)).resolve_left fun e => hf' (by rw [e] at hw; exact hw)
      rw [hR0 fun σ => by
        unfold HubbardPlane.singVec flipLow
        rw [lowVec_zero h3, cellVec_zero_of_not_subset _ (ω (cellIdx l v s')) h3,
          cellVec_zero_of_not_subset _ ((ω (cellIdx l v s')).1, insert s' (ω (cellIdx l v s')).2)
            fun h => h3 ((subset_insert _ _).trans h)]
        ring]
      rw [ite_self]
  · have h3 : ¬(ω (cellIdx l v s)).2 ⊆ insert s A := fun h => h1 fun w hw =>
      (mem_insert.mp (h hw)).resolve_left fun e => hf (by rw [e] at hw; exact hw)
    rw [hR0 fun σ => by
      unfold HubbardPlane.singVec flipLow
      rw [lowVec_zero h3, cellVec_zero_of_not_subset _ (ω (cellIdx l v s)) h3,
        cellVec_zero_of_not_subset _ ((ω (cellIdx l v s)).1, insert s (ω (cellIdx l v s)).2)
          fun h => h3 ((subset_insert _ _).trans h)]
      ring]
    rw [ite_self]

omit [Mesh] in
open Classical in
/-- Area-threshold **Lemma D.2** (`singlet_identity_area`). -/
theorem singlet_identity_area : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L)
    (κ : ℝ) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (s s' z : T2 L),
    5 ≤ l → 16 * l ≤ L → 0 < κ → κ ≤ 1 / 8 → IsHoleFamily Y g →
    s ≠ z → s' ≠ z → cellIdx l v s ≠ cellIdx l v s' →
    (cellIdx l v z = cellIdx l v s ∨ cellIdx l v z = cellIdx l v s') →
    (∀ r, cellIdx l v r = cellIdx l v s ∨ cellIdx l v r = cellIdx l v s' → Near (4 * l) z r) →
    Integrable (fun ω => if WeakWallArea κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧
      ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then ‖singR l v Y g ω s s' z‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if WeakWallArea κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧
      ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then ‖singR l v Y g ω s s' z‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      C * ((if s ∉ insert z Y ∧ s' ∉ insert z Y then HubbardDoping.Spin.pairE s s' (g z) else 0) +
        (κ ^ 2 + 1 / (l : ℝ) ^ 2) * ((sitePairs l Y z s (g z) + sitePairs l Y z s' (g z)) / (l : ℝ) ^ 2) +
        sqn (g z) / (l : ℝ) ^ 4) := by
  obtain ⟨C0, hC0, htwo⟩ := HubbardPlane.singlet_two_cells
  refine ⟨4 * C0, by positivity, ?_⟩
  intro _ L _ l v κ Y g s s' z hl hL hκ hκ8 hg hsz hsz' hc _ hnear
  have hrhs0 : 0 ≤ (if s ∉ insert z Y ∧ s' ∉ insert z Y then HubbardDoping.Spin.pairE s s' (g z) else 0) := by
    split_ifs
    · exact HubbardPlane.walk_pairE_nonneg _ _ _
    · exact le_rfl
  have hsp := sitePairs_nonneg_aux l Y z s (g z)
  have hsp' := sitePairs_nonneg_aux l Y z s' (g z)
  have hN := sqnG_nonneg (g z)
  by_cases hY : ∀ w ∈ Y, cellIdx l v w ≠ cellIdx l v s ∧ cellIdx l v w ≠ cellIdx l v s'
  swap
  · have hnot (ω : T2 L → Label (T2 L)) : ¬(WeakWallArea κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧
        ¬Flipped l v ω s ∧ ¬Flipped l v ω s') := fun hw => hY fun w hw' => ⟨hw.1.1.1 w hw', hw.1.2.1.1 w hw'⟩
    simp only [hnot, ite_false, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  have hsY : s ∉ Y := fun h => (hY s h).1 rfl
  have hsY' : s' ∉ Y := fun h => (hY s' h).2 rfl
  have hsX : s ∉ insert z Y := by simp [hsz, hsY]
  have hsX' : s' ∉ insert z Y := by simp [hsz', hsY']
  have hsD : s ∈ cellSites (cellIdx l v) (insert z Y) (cellIdx l v s) :=
    mem_filter.mpr ⟨mem_univ _, rfl, hsX⟩
  have hsD' : s' ∈ cellSites (cellIdx l v) (insert z Y) (cellIdx l v s') :=
    mem_filter.mpr ⟨mem_univ _, rfl, hsX'⟩
  have hcard := WeakExchange.Flex.cell_card_bounds l (by omega) (by omega) v s z (insert z Y) (by
    intro w hw hwc; rcases mem_insert.mp hw with h | h; exact h; exact absurd hwc (hY w h).1)
  have hcard' := WeakExchange.Flex.cell_card_bounds l (by omega) (by omega) v s' z (insert z Y) (by
    intro w hw hwc; rcases mem_insert.mp hw with h | h; exact h; exact absurd hwc (hY w h).2)
  set A := (cellSites (cellIdx l v) (insert z Y) (cellIdx l v s)).erase s with hAdef
  set A' := (cellSites (cellIdx l v) (insert z Y) (cellIdx l v s')).erase s' with hAdef'
  have hA : insert s A = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s) := insert_erase hsD
  have hA' : insert s' A' = cellSites (cellIdx l v) (insert z Y) (cellIdx l v s') := insert_erase hsD'
  have hsA : s ∉ A := notMem_erase _ _
  have hsA' : s' ∉ A' := notMem_erase _ _
  have hl2 : 25 ≤ l ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hl 2)
  have hmA : l ^ 2 - 2 ≤ A.card := by rw [hAdef, card_erase_of_mem hsD]; have := hcard.2.2.1; omega
  have hmA' : l ^ 2 - 2 ≤ A'.card := by rw [hAdef', card_erase_of_mem hsD']; have := hcard'.2.2.1; omega
  have hdisj : Disjoint (insert s A) (insert s' A') := by
    rw [hA, hA']
    exact disjoint_left.mpr fun w hw hw' =>
      hc ((mem_filter.mp hw).2.1.symm.trans (mem_filter.mp hw').2.1)
  have hS1 := sum_le_sitePairs l Y A z s (g z) hsX fun q hq => by
    have hq' : q ∈ cellSites (cellIdx l v) (insert z Y) (cellIdx l v s) := hA ▸ mem_insert_of_mem hq
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hq'
    exact ⟨fun e => hsA (e ▸ hq), h2, hnear q (Or.inl h1)⟩
  have hS2 := sum_le_sitePairs l Y A' z s' (g z) hsX' fun q hq => by
    have hq' : q ∈ cellSites (cellIdx l v) (insert z Y) (cellIdx l v s') := hA' ▸ mem_insert_of_mem hq
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hq'
    exact ⟨fun e => hsA' (e ▸ hq), h2, hnear q (Or.inr h1)⟩
  obtain ⟨-, hE2⟩ := htwo (T2 L) A A' s s' (l ^ 2 - 2) κ (g z) hdisj hsA hsA' (by omega) hmA hmA' hκ (by linarith)
  have hR3 : ∫ p : Label (T2 L) × Label (T2 L), (if SmallPair A A' κ p.1 p.2 then
      partNorm (insert s A ∪ insert s' A') (HubbardPlane.singVec A A' s s' p.1 p.2) (g z) else 0)
        ∂(labelMeasure (T2 L)).prod (labelMeasure (T2 L)) ≤
      C0 * (HubbardDoping.Spin.pairE s s' (g z) + (κ ^ 2 + 1 / ((l ^ 2 - 2 : ℕ) : ℝ)) *
        ((∑ q ∈ A, HubbardDoping.Spin.pairE s q (g z) + ∑ q ∈ A', HubbardDoping.Spin.pairE s' q (g z)) /
          ((l ^ 2 - 2 : ℕ) : ℝ)) + sqn (g z) / ((l ^ 2 - 2 : ℕ) : ℝ) ^ 2) := by
    refine le_trans (le_of_eq ?_) hE2
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : SmallPair A A' κ p.1 p.2
    · exact (ite_eq_left hp).trans (ite_eq_left hp).symm
    · exact (ite_eq_right hp).trans (ite_eq_right hp).symm
  obtain ⟨hR1, hR2⟩ := singR_integral κ l v Y g s s' z A A' hg hc hA hA'
  have hle := singlet_pointwise_area κ l v Y g s s' z A A' hl hκ hκ8 hc hA hA' hmA hmA'
  have hmeas : Measurable fun ω => if WeakWallArea κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧
      ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then ‖singR l v Y g ω s s' z‖ ^ 2 else 0 :=
    Measurable.ite ((measurable_weakWallArea κ l v Y _ _).inter
      ((measurable_flipped l v s).inter (measurable_flipped l v s')))
      ((measurable_singR l v Y g s s' z).norm.pow_const 2) measurable_const
  have hint : Integrable (fun ω => if WeakWallArea κ l v Y ω (cellIdx l v s) (cellIdx l v s') ∧
      ¬Flipped l v ω s ∧ ¬Flipped l v ω s' then ‖singR l v Y g ω s s' z‖ ^ 2 else 0) (allMeasure _ _) :=
    hR1.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      exact hle ω)
  refine ⟨hint, (integral_mono hint hR1 hle).trans (hR2.le.trans (hR3.trans ?_))⟩
  rw [ite_eq_left ⟨hsX, hsX'⟩]
  have hlam : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hmpos : (0 : ℝ) < ((l ^ 2 - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l ^ 2 - 2 by omega)
  have h2m : (l : ℝ) ^ 2 ≤ 2 * ((l ^ 2 - 2 : ℕ) : ℝ) := by exact_mod_cast (show l ^ 2 ≤ 2 * (l ^ 2 - 2) by omega)
  have hpow : (l : ℝ) ^ 4 = ((l : ℝ) ^ 2) ^ 2 := by ring
  rw [hpow]
  exact singlet_scale C0 _ (κ ^ 2) _ _ _ _ _ hC0.le (HubbardPlane.walk_pairE_nonneg _ _ _) (sq_nonneg κ) hmpos hlam h2m _
    (add_le_add hS1 hS2)
    (add_nonneg (sum_nonneg fun q _ => HubbardPlane.walk_pairE_nonneg _ _ _) (sum_nonneg fun q _ => HubbardPlane.walk_pairE_nonneg _ _ _)) hN

omit [Mesh] in
/-- General offset `sitePairs` sum via `loopG`: for any nonzero offset `u` with `|u| ≤ 4 * l`,
`∑ Y, ∑ z, sitePairs l Y z (z + tor2 u) (f Y z) ≤ C * l⁴ * kinG f`. -/
theorem sitePairs_shift_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (f : Fam L) (u : Fin 2 → ℤ),
    1 ≤ l → C * l ≤ L → (∀ Y, IsHoleFamily Y (f Y)) → (∀ j, |u j| ≤ 4 * l) → u ≠ 0 →
    ∑ Y : Finset (T2 L), ∑ z : T2 L, sitePairs l Y z (z + tor2 u) (f Y z) ≤
      C * (l : ℝ) ^ 4 * kinG f := by
  obtain ⟨D, hD, Hloop⟩ := loopG
  refine ⟨1600 * D + 16, by positivity, ?_⟩
  intro _ L _ l f u hl hL hf hu hu0
  classical
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hK := kinG_nonneg f
  have hL4 : D * ((4 * l : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
  have hsite : ∀ Y (z : T2 L), sitePairs l Y z (z + tor2 u) (f Y z) ≤
      ∑ w ∈ offBox (4 * l), if w = 0 ∨ w = u then 0 else
        if z + tor2 u ∉ insert z Y ∧ z + tor2 w ∉ insert z Y then
          HubbardDoping.Spin.pairE (z + tor2 u) (z + tor2 w) (f Y z) else 0 := by
    intro Y z
    unfold sitePairs
    by_cases huX : z + tor2 u ∈ insert z Y
    · have hzero : (∑ q : T2 L, if z + tor2 u ≠ q ∧ z + tor2 u ∉ insert z Y ∧ q ∉ insert z Y ∧ Near (4 * l) z q then
          HubbardDoping.Spin.pairE (z + tor2 u) q (f Y z) else 0) = 0 :=
        sum_eq_zero fun q _ => ite_eq_right fun h => h.2.1 huX
      rw [hzero]
      exact sum_nonneg fun w _ => by split_ifs <;> first | exact le_rfl | exact HubbardPlane.walk_pairE_nonneg ..
    have h1 : (∑ q : T2 L, if z + tor2 u ≠ q ∧ z + tor2 u ∉ insert z Y ∧ q ∉ insert z Y ∧ Near (4 * l) z q then
        HubbardDoping.Spin.pairE (z + tor2 u) q (f Y z) else 0) =
        ∑ q : T2 L, if Near (4 * l) z q then
          (if z + tor2 u ≠ q ∧ q ∉ insert z Y then HubbardDoping.Spin.pairE (z + tor2 u) q (f Y z) else 0)
        else 0 := by
      refine sum_congr rfl fun q _ => by
        by_cases h1 : z + tor2 u ≠ q <;> by_cases h2 : q ∉ insert z Y <;> by_cases h3 : Near (4 * l) z q <;>
          simp [huX, h1, h2, h3]
    rw [h1]
    refine (sum_near_le (4 * l) z (fun q => if z + tor2 u ≠ q ∧ q ∉ insert z Y then
        HubbardDoping.Spin.pairE (z + tor2 u) q (f Y z) else 0)
      (fun q => by split_ifs; exact HubbardPlane.walk_pairE_nonneg ..; exact le_rfl)).trans ?_
    refine sum_le_sum fun w hw => ?_
    by_cases hw0 : w = 0
    · subst hw0
      have hz0 : z + tor2 (0 : Fin 2 → ℤ) = z := by ext j; simp [tor2]
      rw [ite_eq_left (Or.inl rfl), hz0, ite_eq_right (fun h => h.2 (mem_insert_self z Y))]
    by_cases hwu : w = u
    · subst hwu
      rw [ite_eq_left (Or.inr rfl), ite_eq_right (fun h => h.1 rfl)]
    rw [ite_eq_right (not_or.mpr ⟨hw0, hwu⟩)]
    by_cases hwX : z + tor2 w ∈ insert z Y
    · simp [hwX]
    · simp only [huX, hwX, not_false_eq_true, and_self, ite_true, and_true]
      split_ifs
      · exact le_rfl
      · exact HubbardPlane.walk_pairE_nonneg ..
  calc ∑ Y : Finset (T2 L), ∑ z : T2 L, sitePairs l Y z (z + tor2 u) (f Y z)
      ≤ ∑ Y : Finset (T2 L), ∑ z : T2 L, ∑ w ∈ offBox (4 * l),
          if w = 0 ∨ w = u then 0 else
            if z + tor2 u ∉ insert z Y ∧ z + tor2 w ∉ insert z Y then
              HubbardDoping.Spin.pairE (z + tor2 u) (z + tor2 w) (f Y z) else 0 :=
        sum_le_sum fun Y _ => sum_le_sum fun z _ => hsite Y z
    _ = ∑ w ∈ offBox (4 * l), ∑ Y : Finset (T2 L), ∑ z : T2 L,
          if w = 0 ∨ w = u then 0 else
            if z + tor2 u ∉ insert z Y ∧ z + tor2 w ∉ insert z Y then
              HubbardDoping.Spin.pairE (z + tor2 u) (z + tor2 w) (f Y z) else 0 := by
        trans ∑ Y : Finset (T2 L), ∑ w ∈ offBox (4 * l), ∑ z : T2 L,
            if w = 0 ∨ w = u then 0 else
              if z + tor2 u ∉ insert z Y ∧ z + tor2 w ∉ insert z Y then
                HubbardDoping.Spin.pairE (z + tor2 u) (z + tor2 w) (f Y z) else 0
        · exact sum_congr rfl fun Y _ => sum_comm
        · exact sum_comm
    _ ≤ ∑ _w ∈ offBox (4 * l), D * ((4 * l : ℕ) : ℝ) ^ 2 * kinG f := by
        refine sum_le_sum fun w hw => ?_
        by_cases hwu : w = 0 ∨ w = u
        · simp [hwu]; positivity
        · push Not at hwu
          simp only [ite_eq_right (not_or.mpr hwu)]
          have h := Hloop L (4 * l) (sg0 L) f u w (by omega) hL4 hf
            (fun j => by push_cast; exact hu j) (fun j => by push_cast; exact mem_offBox.mp hw j)
            hu0 hwu.1 (Ne.symm hwu.2)
          exact h
    _ = (8 * (l : ℝ) + 1) ^ 2 * (16 * D * (l : ℝ) ^ 2 * kinG f) := by
        rw [sum_const, card_offBox, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (9 * (l : ℝ)) ^ 2 * (16 * D * (l : ℝ) ^ 2 * kinG f) := by
        gcongr; linarith
    _ ≤ (1600 * D + 16) * (l : ℝ) ^ 4 * kinG f := by
        have : 0 ≤ (l : ℝ) ^ 4 * kinG f := by positivity
        nlinarith

/-- Any site `r` in cell `I` or `nxtCell l I a` is within `Near (4 * l)` of any `z` in cell `I`. -/
lemma near_own_or_nxt_cell {l : ℕ} (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v : T2 L) (a : Fin 2)
    {z r : T2 L} (hr : cellIdx l v r = cellIdx l v z ∨ cellIdx l v r = nxtCell l (cellIdx l v z) a) :
    Near (4 * l) z r := by
  rcases hr with h | h
  · exact near_mono (by omega) (near_of_same_cell l (by omega) (by omega) v z r h.symm)
  · set I := cellIdx l v z with hI
    have hIv : ValidCell l I := valid_cellIdx l (by omega) (by omega) v z
    have hcoords := (ValidCell.cellIdx_eq_iff l (by omega) v z I hIv).mp rfl
    have hI'v : ValidCell l (nxtCell l I a) := valid_nxt l (by omega) (by omega) I a hIv
    have hrc := (ValidCell.cellIdx_eq_iff l (by omega) v r _ hI'v).mp h
    let u : Fin 2 → ℤ := fun j =>
      if j = a then
        if (I a).val + 1 < num l L then
          ((r a - v a).val : ℤ) - ((z a - v a).val : ℤ)
        else
          ((r a - v a).val : ℤ) + (L : ℤ) - ((z a - v a).val : ℤ)
      else ((r j - v j).val : ℤ) - ((z j - v j).val : ℤ)
    refine ⟨u, ?_, ?_⟩
    · intro j
      dsimp only [u]
      have hz_j := hcoords j
      have hr_j := hrc j
      have hlen_j := (Mesh.bound l L j.val (I j).val (by omega) (by omega)).2
      by_cases hja : j = a
      · rw [hja] at hz_j hr_j hlen_j ⊢
        rw [ite_eq_left rfl]
        have hlenB := (Mesh.bound l L a.val (nxtCell l I a a).val (by omega) (by omega)).2
        have hnxt_val : (nxtCell l I a a).val = if (I a).val + 1 < num l L then (I a).val + 1 else 0 := by
          unfold nxtCell; rw [Function.update_self]
          split_ifs with hlt
          · exact ZMod.val_natCast_of_lt (lt_of_lt_of_le hlt (num_le l L (by omega)))
          · simp
        rw [hnxt_val] at hr_j hlenB
        split_ifs with hlt
        · rw [ite_eq_left hlt] at hr_j hlenB
          have hstep := Mesh.step l L a.val (I a).val hlt
          rw [abs_le]; constructor <;> omega
        · rw [ite_eq_right hlt] at hr_j hlenB
          have hIa := hIv a
          have hlast := Mesh.last l L a.val (I a).val (by omega)
          have hzero := Mesh.zero l L a.val
          rw [abs_le]; constructor <;> omega
      · rw [ite_eq_right hja]
        have hsame : nxtCell l I a j = I j := by unfold nxtCell; rw [Function.update_of_ne hja]
        rw [hsame] at hr_j
        rw [abs_le]; constructor <;> omega
    · funext j
      simp only [Pi.add_apply, u]
      by_cases hja : j = a
      · rw [hja, ite_eq_left rfl]
        split_ifs
        · push_cast
          simp only [ZMod.natCast_zmod_val]
          ring
        · push_cast
          simp only [ZMod.natCast_zmod_val, ZMod.natCast_self]
          ring
      · rw [ite_eq_right hja]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        ring

open Classical in
/-- Wall-singlet site integrand at `s` with `cellPos s = lenS s - 2*b - 2`. -/
def singWallAt (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (s : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  if cellPos l v a s = lenS l v a s - 2 * b - 2 ∧
      cellIdx l v (s - ee a) = cellIdx l v s ∧
      cellIdx l v (sh a (4 * b + 3) s) = nxtCell l (cellIdx l v s) a ∧
      WeakWallArea κ l v Y ω (cellIdx l v s) (cellIdx l v (sh a (4 * b + 3) s)) ∧
      ¬Flipped l v ω s ∧ ¬Flipped l v ω (sh a (4 * b + 3) s) then
    ‖singR l v Y g ω s (sh a (4 * b + 3) s) (s - ee a)‖ ^ 2
  else 0

omit [Mesh] in
set_option maxHeartbeats 700000 in
/-- Integrated sum of `singWallAt` over `v, Y, s`. -/
theorem singWall_sum (b : ℕ) (hb : 1 ≤ b) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (f : Fam L) (a : Fin 2),
      5 ≤ l → 4 * b + 4 ≤ l → C_b * (l : ℝ) ≤ L → 0 < κ → κ ≤ 1 / 8 →
      (∀ Y, IsHoleFamily Y (f Y)) →
      (∀ v Y, Integrable (fun ω => ∑ s : T2 L, singWallAt b κ l v Y (f Y) a s ω) (allMeasure _ _)) ∧
      ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ s : T2 L, singWallAt b κ l v Y (f Y) a s ω) ∂allMeasure _ _ ≤
        (L : ℝ) ^ 2 * (C_b * (((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f) + holeG f / (l : ℝ) ^ 5)) := by
  obtain ⟨Cs, hCs, hsing⟩ := singlet_identity_area
  obtain ⟨Cl, hCl, hloop⟩ := loopG
  obtain ⟨Cp, hCp, hshift⟩ := sitePairs_shift_sum
  obtain ⟨C1, hC1, h1⟩ := loop_pair_sumsG loopG
  set D : ℝ := max (max Cl Cp) (max C1 16) with hD
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_right _ _ |>.trans (le_max_right _ _))
  refine ⟨4 * Cs * (Cl * (4 * (b : ℝ) + 4) ^ 2 + Cp + C1 + 1) + 16 * D + 16 * (4 * (b : ℝ) + 4), by positivity, ?_⟩
  intro _ L _ l κ f a hl hbl hCL hκ hκ8 hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hCb_ge_D : 16 * D ≤ 4 * Cs * (Cl * (4 * (b : ℝ) + 4) ^ 2 + Cp + C1 + 1) + 16 * D + 16 * (4 * (b : ℝ) + 4) := by
    have : 0 ≤ 4 * Cs * (Cl * (4 * (b : ℝ) + 4) ^ 2 + Cp + C1 + 1) := by positivity
    have : 0 ≤ 16 * (4 * (b : ℝ) + 4) := by positivity
    linarith
  have hL16 : 16 * l ≤ L := by
    have h16 : (16 : ℝ) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hK := kinG_nonneg f
  have hH := holeG_nonneg f
  set M : ℕ := 4 * b + 3
  have hsz : ∀ s : T2 L, s ≠ s - ee a := fun s => (neighbor_ne (by omega) a s (s - ee a) (Or.inr rfl)).symm
  have hsz' : ∀ s : T2 L, sh a M s ≠ s - ee a := by
    intro s h
    have h1 : sh a (M + 1) (s - ee a) = s - ee a := by
      have : sh a (M + 1) (s - ee a) = sh a M s := by
        funext j; by_cases hj : j = a
        · rw [hj]; simp only [sh, ee, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]; ring
        · simp [sh, ee, hj]
      rwa [this]
    have h2 := congrFun h1 a
    simp only [sh, Pi.add_apply, Pi.single_eq_same, add_eq_left] at h2
    have h3 : ((M + 1 : ℕ) : ZMod L).val = 0 := by rw [h2]; simp
    rw [ZMod.val_natCast_of_lt (by omega : M + 1 < L)] at h3
    omega
  have each : ∀ v Y s, Integrable (singWallAt b κ l v Y (f Y) a s) (allMeasure _ _) ∧
      ∫ ω, singWallAt b κ l v Y (f Y) a s ω ∂allMeasure _ _ ≤
        if cellPos l v a s = lenS l v a s - 2 * b - 2 then
          Cs * ((if s ∉ insert (s - ee a) Y ∧ sh a M s ∉ insert (s - ee a) Y then
              HubbardDoping.Spin.pairE s (sh a M s) (f Y (s - ee a)) else 0) +
            (κ ^ 2 + 1 / (l : ℝ) ^ 2) *
              ((sitePairs l Y (s - ee a) s (f Y (s - ee a)) +
                sitePairs l Y (s - ee a) (sh a M s) (f Y (s - ee a))) / (l : ℝ) ^ 2) +
            sqn (f Y (s - ee a)) / (l : ℝ) ^ 4)
        else 0 := by
    intro v Y s
    classical
    by_cases hp : cellPos l v a s = lenS l v a s - 2 * b - 2 ∧
        cellIdx l v (s - ee a) = cellIdx l v s ∧
        cellIdx l v (sh a M s) = nxtCell l (cellIdx l v s) a
    · have hne : cellIdx l v s ≠ cellIdx l v (sh a M s) := by
        rw [hp.2.2]
        exact (nxt_ne l (by omega) (by omega) _ a (valid_cellIdx l (by omega) (by omega) v s)).symm
      have hnear : ∀ r, cellIdx l v r = cellIdx l v s ∨ cellIdx l v r = cellIdx l v (sh a M s) →
          Near (4 * l) (s - ee a) r := by
        intro r hr
        refine near_own_or_nxt_cell hl hL16 v a ?_
        rw [hp.2.1]; rwa [hp.2.2] at hr
      obtain ⟨h1', h2'⟩ := hsing L l v κ Y (f Y) s (sh a M s) (s - ee a)
        hl hL16 hκ hκ8 (hf Y) (hsz s) (hsz' s) hne (Or.inl hp.2.1) hnear
      have heq : singWallAt b κ l v Y (f Y) a s = fun ω =>
          if WeakWallArea κ l v Y ω (cellIdx l v s) (cellIdx l v (sh a M s)) ∧
            ¬Flipped l v ω s ∧ ¬Flipped l v ω (sh a M s) then
            ‖singR l v Y (f Y) ω s (sh a M s) (s - ee a)‖ ^ 2 else 0 := by
        funext ω; unfold singWallAt; simp [M, hp]
      rw [heq, ite_eq_left hp.1]
      exact ⟨h1', h2'⟩
    · have heq : singWallAt b κ l v Y (f Y) a s = fun _ => 0 := by
        funext ω; unfold singWallAt; exact ite_eq_right fun h => hp ⟨h.1, h.2.1, h.2.2.1⟩
      rw [heq, integral_zero]
      refine ⟨integrable_zero _ _ _, ?_⟩
      by_cases hp1 : cellPos l v a s = lenS l v a s - 2 * b - 2
      · rw [ite_eq_left hp1]
        have := sitePairs_nonneg_aux l Y (s - ee a) s (f Y (s - ee a))
        have := sitePairs_nonneg_aux l Y (s - ee a) (sh a M s) (f Y (s - ee a))
        have := sqnG_nonneg (f Y (s - ee a))
        have : 0 ≤ if s ∉ insert (s - ee a) Y ∧ sh a M s ∉ insert (s - ee a) Y then
            HubbardDoping.Spin.pairE s (sh a M s) (f Y (s - ee a)) else 0 := by
          split_ifs; exact HubbardPlane.walk_pairE_nonneg ..; exact le_rfl
        positivity
      · rw [ite_eq_right hp1]
  refine ⟨fun v Y => integrable_finsetSum _ fun s _ => (each v Y s).1, ?_⟩
  let T : ℕ → ℕ := fun n => lenCell l L a.val n - 2 * b - 2
  have hcnt : ∀ s : T2 L,
      ∑ v : T2 L, (if cellPos l v a s = lenS l v a s - 2 * b - 2 then (1 : ℝ) else 0) ≤ (L : ℝ) ^ 2 / (l : ℝ) := by
    intro s
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (by linarith)]
    have hc := count_pos (by omega : 1 ≤ l) (by omega : l ≤ L) a s T
    have hr : ((l * (univ.filter fun v : T2 L => cellPos l v a s = T (cellIdx l v s a).val).card : ℕ) : ℝ) ≤
        ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hr
    have hfeq : (univ.filter fun v : T2 L => cellPos l v a s = lenS l v a s - 2 * b - 2) =
        (univ.filter fun v : T2 L => cellPos l v a s = T (cellIdx l v s a).val) := rfl
    rw [hfeq]; linarith
  -- Bound the four sums over `Y, s` (reindexing `z = s - ee a`):
  let B : Finset (T2 L) → T2 L → ℝ := fun Y s =>
    Cs * ((if s ∉ insert (s - ee a) Y ∧ sh a M s ∉ insert (s - ee a) Y then
        HubbardDoping.Spin.pairE s (sh a M s) (f Y (s - ee a)) else 0) +
      (κ ^ 2 + 1 / (l : ℝ) ^ 2) *
        ((sitePairs l Y (s - ee a) s (f Y (s - ee a)) +
          sitePairs l Y (s - ee a) (sh a M s) (f Y (s - ee a))) / (l : ℝ) ^ 2) +
      sqn (f Y (s - ee a)) / (l : ℝ) ^ 4)
  have hBnn : ∀ Y s, 0 ≤ B Y s := fun Y s => by
    dsimp [B]
    have := sitePairs_nonneg_aux l Y (s - ee a) s (f Y (s - ee a))
    have := sitePairs_nonneg_aux l Y (s - ee a) (sh a M s) (f Y (s - ee a))
    have := sqnG_nonneg (f Y (s - ee a))
    have : 0 ≤ if s ∉ insert (s - ee a) Y ∧ sh a M s ∉ insert (s - ee a) Y then
        HubbardDoping.Spin.pairE s (sh a M s) (f Y (s - ee a)) else 0 := by
      split_ifs; exact HubbardPlane.walk_pairE_nonneg ..; exact le_rfl
    positivity
  have hsum_step : ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ s : T2 L, singWallAt b κ l v Y (f Y) a s ω) ∂allMeasure _ _ ≤
      ((L : ℝ) ^ 2 / (l : ℝ)) * ∑ Y : Finset (T2 L), ∑ s : T2 L, B Y s := by
    calc _ ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ s : T2 L,
          if cellPos l v a s = lenS l v a s - 2 * b - 2 then B Y s else 0 := by
          refine sum_le_sum fun v _ => sum_le_sum fun Y _ => ?_
          rw [integral_finsetSum _ fun s _ => (each v Y s).1]
          exact sum_le_sum fun s _ => (each v Y s).2
      _ = ∑ Y : Finset (T2 L), ∑ s : T2 L,
            (∑ v : T2 L, if cellPos l v a s = lenS l v a s - 2 * b - 2 then (1 : ℝ) else 0) * B Y s := by
          rw [sum_comm]
          refine sum_congr rfl fun Y _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun s _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun v _ => by split_ifs <;> simp
      _ ≤ ∑ Y : Finset (T2 L), ∑ s : T2 L, ((L : ℝ) ^ 2 / (l : ℝ)) * B Y s :=
          sum_le_sum fun Y _ => sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hcnt s) (hBnn Y s)
      _ = _ := by simp only [← mul_sum]
  -- Reindex `z = s - ee a` so `s = z + ee a` and `sh a M s = z + tor2 (Pi.single a (M + 1))`.
  have hS1 : ∑ Y : Finset (T2 L), ∑ s : T2 L,
      (if s ∉ insert (s - ee a) Y ∧ sh a M s ∉ insert (s - ee a) Y then
        HubbardDoping.Spin.pairE s (sh a M s) (f Y (s - ee a)) else 0) ≤
      Cl * ((M + 1 : ℕ) : ℝ) ^ 2 * kinG f := by
    have hClL : Cl * ((M + 1 : ℕ) : ℝ) ≤ L := by
      have h1 : Cl ≤ D := (le_max_left _ _).trans (le_max_left _ _)
      have h2 : ((M + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast (show M + 1 ≤ l by omega)
      nlinarith
    have h := hloop L (M + 1) (sg0 L) f (Pi.single a 1) (Pi.single a (M + 1 : ℤ)) (by omega) hClL hf
      (fun j => by by_cases hj : j = a <;> simp [hj]; omega)
      (fun j => by by_cases hj : j = a <;> simp [hj,abs_of_nonneg (by positivity : (0:ℤ) ≤ M+1)] <;> omega)
      (fun h0 => by simpa using congrFun h0 a)
      (fun h0 => by have := congrFun h0 a; simp at this <;> omega)
      (fun heq => by have := congrFun heq a; simp at this <;> omega)
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun Y _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight (ee a : T2 L)) _ _ fun s => ?_
    have e1 : s - ee a + (fun j => (((Pi.single a (1 : ℤ) : Fin 2 → ℤ) j : ℤ) : ZMod L)) = s := by
      funext j; by_cases hj : j = a <;> simp [ee, hj]
    have e2 : s - ee a + (fun j => (((Pi.single a (M + 1 : ℤ) : Fin 2 → ℤ) j : ℤ) : ZMod L)) = sh a M s := by
      funext j; by_cases hj : j = a
      · subst hj; simp [ee, sh] <;> ring
      · simp [ee, sh, hj]
    simp only [show (Equiv.subRight (ee a : T2 L)) s = s-ee a from rfl, e1, e2]
  have hS2 : ∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s - ee a) s (f Y (s - ee a)) ≤
      C1 * (l : ℝ) ^ 4 * kinG f := by
    have hC1L : C1 * (l : ℝ) ≤ L := by
      have : C1 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
      nlinarith
    have hp1 := (h1 L l (fun _ _ => 1) f hl hC1L hf).1
    have hre : ∀ Y, ∑ s : T2 L, sitePairs l Y (s - ee a) s (f Y (s - ee a)) =
        ∑ z : T2 L, sitePairs l Y z (z + Pi.single a 1) (f Y z) := fun Y =>
      Fintype.sum_equiv (Equiv.subRight (ee a : T2 L)) _ _ fun s => by
        change sitePairs l Y (s - ee a) s (f Y (s - ee a)) =
          sitePairs l Y (s - ee a) ((s - ee a) + ee a) (f Y (s - ee a))
        rw [sub_add_cancel]
    simp_rw [hre]
    have hstep : ∀ Y : Finset (T2 L), ∑ z : T2 L, sitePairs l Y z (z + Pi.single a 1) (f Y z) ≤
        ∑ c : Fin 2, ∑ z : T2 L, sitePairs l Y z (z + Pi.single c 1) (f Y z) := fun Y => by
      rw [Fin.sum_univ_two]
      have h0 : 0 ≤ ∑ z : T2 L, sitePairs l Y z (z + Pi.single 0 1) (f Y z) :=
        sum_nonneg fun z _ => sitePairs_nonneg_aux l Y z (z + Pi.single 0 1) (f Y z)
      have h1' : 0 ≤ ∑ z : T2 L, sitePairs l Y z (z + Pi.single 1 1) (f Y z) :=
        sum_nonneg fun z _ => sitePairs_nonneg_aux l Y z (z + Pi.single 1 1) (f Y z)
      fin_cases a
      · exact le_add_of_nonneg_right h1'
      · exact le_add_of_nonneg_left h0
    exact (sum_le_sum fun Y _ => hstep Y).trans (hp1.trans (le_of_eq (by ring)))
  have hS3 : ∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s - ee a) (sh a M s) (f Y (s - ee a)) ≤
      Cp * (l : ℝ) ^ 4 * kinG f := by
    have hCpL : Cp * (l : ℝ) ≤ L := by
      have : Cp ≤ D := (le_max_right _ _).trans (le_max_left _ _)
      nlinarith
    have hs := hshift L l f (Pi.single a (M + 1 : ℤ)) (by omega) hCpL hf
      (fun j => by by_cases hj : j = a <;> simp [hj,abs_of_nonneg (by positivity : (0:ℤ) ≤ M+1)] <;> omega)
      (fun h0 => by have := congrFun h0 a; simp at this <;> omega)
    refine le_trans (le_of_eq ?_) hs
    refine sum_congr rfl fun Y _ => Fintype.sum_equiv (Equiv.subRight (ee a : T2 L)) _ _ fun s => ?_
    have e2 : s - ee a + tor2 (Pi.single a (M + 1 : ℤ)) = sh a M s := by
      funext j; by_cases hj : j = a
      · subst hj; simp [ee, sh, tor2] <;> ring
      · simp [ee, sh, tor2, hj]
    simp only [show (Equiv.subRight (ee a : T2 L)) s = s-ee a from rfl, e2]
  have hS4 : ∑ Y : Finset (T2 L), ∑ s : T2 L, sqn (f Y (s - ee a)) = holeG f := by
    unfold holeG
    refine sum_congr rfl fun Y _ => Fintype.sum_equiv (Equiv.subRight (ee a : T2 L)) _ _ fun _ => rfl
  have hBsum : ∑ Y : Finset (T2 L), ∑ s : T2 L, B Y s ≤
      Cs * (Cl * ((M + 1 : ℕ) : ℝ) ^ 2 * kinG f +
        (κ ^ 2 + 1 / (l : ℝ) ^ 2) * ((C1 + Cp) * (l : ℝ) ^ 2 * kinG f) +
        holeG f / (l : ℝ) ^ 4) := by
    have he : ∑ Y : Finset (T2 L), ∑ s : T2 L, B Y s =
        Cs * ((∑ Y, ∑ s, if s ∉ insert (s - ee a) Y ∧ sh a M s ∉ insert (s - ee a) Y then
            HubbardDoping.Spin.pairE s (sh a M s) (f Y (s - ee a)) else 0) +
          (κ ^ 2 + 1 / (l : ℝ) ^ 2) *
            (((∑ Y, ∑ s, sitePairs l Y (s - ee a) s (f Y (s - ee a))) +
              (∑ Y, ∑ s, sitePairs l Y (s - ee a) (sh a M s) (f Y (s - ee a)))) / (l : ℝ) ^ 2) +
          (∑ Y, ∑ s, sqn (f Y (s - ee a))) / (l : ℝ) ^ 4) := by
      simp only [B, ← mul_sum, sum_add_distrib, ← sum_div]
    rw [he, hS4]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hS1 ?_) le_rfl) hCs.le
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h23 := add_le_add hS2 hS3
    linarith
  refine hsum_step.trans ((mul_le_mul_of_nonneg_left hBsum (by positivity)).trans ?_)
  have hMcast : ((M + 1 : ℕ) : ℝ) = 4 * (b : ℝ) + 4 := by dsimp [M]; push_cast; ring
  rw [hMcast]
  have h1l : Cl * (4 * (b : ℝ) + 4) ^ 2 * kinG f / (l : ℝ) =
      Cl * (4 * (b : ℝ) + 4) ^ 2 * (1 / (l : ℝ) * kinG f) := by ring
  have hκdiv : (κ ^ 2 + 1 / (l : ℝ) ^ 2) * ((C1 + Cp) * (l : ℝ) ^ 2 * kinG f) / (l : ℝ) =
      (C1 + Cp) * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f) := by field_simp <;> ring
  have hHdiv : holeG f / (l : ℝ) ^ 4 / (l : ℝ) = holeG f / (l : ℝ) ^ 5 := by field_simp <;> ring
  have hrew : ((L : ℝ) ^ 2 / (l : ℝ)) * (Cs * (Cl * (4 * (b : ℝ) + 4) ^ 2 * kinG f +
      (κ ^ 2 + 1 / (l : ℝ) ^ 2) * ((C1 + Cp) * (l : ℝ) ^ 2 * kinG f) + holeG f / (l : ℝ) ^ 4)) =
      (L : ℝ) ^ 2 * (Cs * (Cl * (4 * (b : ℝ) + 4) ^ 2 * (1 / (l : ℝ) * kinG f) +
        (C1 + Cp) * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f) + holeG f / (l : ℝ) ^ 5)) := by
    have : (l : ℝ) ≠ 0 := by linarith
    field_simp <;> ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hK1 : 1 / (l : ℝ) * kinG f ≤ (κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f := by
    have : 0 ≤ κ ^ 2 * (l : ℝ) * kinG f := by positivity
    linarith
  have hA : Cs * (Cl * (4 * (b : ℝ) + 4) ^ 2 * (1 / (l : ℝ) * kinG f) +
      (C1 + Cp) * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f) + holeG f / (l : ℝ) ^ 5) ≤
      Cs * (Cl * (4 * (b : ℝ) + 4) ^ 2 + Cp + C1 + 1) *
        ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f + holeG f / (l : ℝ) ^ 5) := by
    have t1 : Cl * (4 * (b : ℝ) + 4) ^ 2 * (1 / (l : ℝ) * kinG f) ≤
        Cl * (4 * (b : ℝ) + 4) ^ 2 * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f) :=
      mul_le_mul_of_nonneg_left hK1 (by positivity)
    have hnn1 : 0 ≤ (κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f := by positivity
    have hnn2 : 0 ≤ holeG f / (l : ℝ) ^ 5 := by positivity
    have hnn3 : 0 ≤ Cl * (4 * (b : ℝ) + 4) ^ 2 + Cp + C1 := by positivity
    have h2 : Cl * (4 * (b : ℝ) + 4) ^ 2 * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f) +
        (C1 + Cp) * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f) + holeG f / (l : ℝ) ^ 5 ≤
        (Cl * (4 * (b : ℝ) + 4) ^ 2 + Cp + C1 + 1) *
          ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f + holeG f / (l : ℝ) ^ 5) := by
      linarith only [hnn1, mul_nonneg hnn3 hnn2]
    rw [mul_assoc Cs (Cl * (4 * (b : ℝ) + 4) ^ 2 + Cp + C1 + 1)]
    exact mul_le_mul_of_nonneg_left ((add_le_add (add_le_add t1 le_rfl) le_rfl).trans h2) hCs.le
  refine hA.trans ?_
  have hnn : 0 ≤ (κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f + holeG f / (l : ℝ) ^ 5 := by positivity
  refine mul_le_mul_of_nonneg_right ?_ hnn
  have : 0 ≤ Cs * (Cl * (4 * (b : ℝ) + 4) ^ 2 + Cp + C1 + 1) := by positivity
  have : 0 ≤ 16 * D + 16 * (4 * (b : ℝ) + 4) := by positivity
  linarith

end SingletArea

/-! ### Area-threshold noise bond (`CalmBond`) and fixed-position `pairAt`/`noiseAt`/`dipAt` sums -/

section NoiseAndPos

variable [Mesh] {L : ℕ} [NeZero L]

/-- A wall bond whose two cells have no hole of `Y` and satisfy `8 * |B| ≤ l² - 1`,
with unflipped endpoints. -/
def CalmBond (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (a : Fin 2) (x : T2 L) : Prop :=
  cellIdx l v x ≠ cellIdx l v (x + ee a) ∧
  ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + ee a) ∧
  (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x + ee a)) ∧
  8 * (ω (cellIdx l v x)).2.card ≤ l ^ 2 - 1 ∧
  8 * (ω (cellIdx l v (x + ee a))).2.card ≤ l ^ 2 - 1

lemma measurable_calmBond (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2) (x : T2 L) :
    MeasurableSet {ω : T2 L → Label (T2 L) | CalmBond l v Y ω a x} := by
  unfold CalmBond Flipped
  exact (measurable_const_event _).inter
    ((measurable_label_set (cellIdx l v x) fun B => ¬x ∈ B).inter
      ((measurable_label_set (cellIdx l v (x + ee a)) fun B => ¬x + ee a ∈ B).inter
        ((measurable_const_event _).inter
          ((measurable_label_set (cellIdx l v x) fun B => 8 * B.card ≤ l ^ 2 - 1).inter
            (measurable_label_set (cellIdx l v (x + ee a)) fun B => 8 * B.card ≤ l ^ 2 - 1)))))

omit [NeZero L] in
lemma calmBond_of_quietArea {l : ℕ} (hl : 5 ≤ l) {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8)
    {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)} {a : Fin 2} {x : T2 L}
    (hne : cellIdx l v x ≠ cellIdx l v (x + ee a))
    (hf1 : ¬Flipped l v ω x) (hf2 : ¬Flipped l v ω (x + ee a))
    (hq1 : QuietArea κ l v Y ω (cellIdx l v x))
    (hq2 : QuietArea κ l v Y ω (cellIdx l v (x + ee a))) :
    CalmBond l v Y ω a x := by
  have h8 : ∀ B : Finset (T2 L), (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 → 8 * B.card ≤ l ^ 2 - 1 := by
    intro B hB
    have hl2 : (25 : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast (le_trans (by norm_num) (Nat.pow_le_pow_left hl 2))
    have hκ2 : κ ^ 2 ≤ 1 / 64 := by nlinarith
    have h1 : (8 * B.card + 1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    have h2 : 8 * B.card + 1 ≤ l ^ 2 := by exact_mod_cast h1
    omega
  exact ⟨hne, hf1, hf2, fun z hz => ⟨hq1.1 z hz, hq2.1 z hz⟩, h8 _ hq1.2, h8 _ hq2.2⟩

open Classical in
/-- Area-threshold **Lemma D.1 (c)** (`e = true`, uncertainty of the second cell across a wall bond). -/
theorem noise_bond_area (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) (x : T2 L) :
    Integrable (fun ω => if CalmBond l v Y ω a x then
      ‖nAmp l v Y g ω (cellIdx l v (x + ee a)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y g ω (cellIdx l v (x + ee a)) x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if CalmBond l v Y ω a x then
      ‖nAmp l v Y g ω (cellIdx l v (x + ee a)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y g ω (cellIdx l v (x + ee a)) x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + ee a) then 0 else
        80000 * (sqn (hopVec g a x) / (l : ℝ) ^ 2 +
          (sitePairs l Y x (x + ee a) (g x) + sqn (g x)) / (l : ℝ) ^ 4 +
          nearPairs l Y x (g x) / (l : ℝ) ^ 6) := by
  have hs := sitePairs_nonneg_aux l Y x (x + ee a) (g x)
  have hn := nearPairs_nonneg_aux l Y x (g x)
  have hq := sqn_nonneg_aux (g x)
  have hhop := sqn_nonneg_aux (hopVec g a x)
  by_cases hc : cellIdx l v x = cellIdx l v (x + ee a)
  · rw [ite_eq_left hc]
    have hnot : ∀ ω, ¬CalmBond l v Y ω a x := fun ω h => h.1 hc
    simp only [hnot, ite_false, integral_zero]
    exact ⟨integrable_zero _ _ _, le_rfl⟩
  rw [ite_eq_right hc]
  by_cases hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x + ee a)
  swap
  · have hnot : ∀ ω, ¬CalmBond l v Y ω a x := fun ω h => hY h.2.2.2.1
    simp only [hnot, ite_false, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  have hphase (ω : T2 L → Label (T2 L)) : bondPhase l v ω a x =
      wallPhase (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + ee a))).1) := by
    simp only [bondPhase]; exact ite_eq_right hc
  have hx : x ∉ Y := fun h => (hY x h).1 rfl
  have hy : x + ee a ∉ Y := fun h => (hY _ h).2 rfl
  have hne : x + ee a ≠ x := neighbor_ne (by omega) a x _ (Or.inl rfl)
  have hW := measurable_calmBond l v Y a x
  have hhopeq : hopVec g a x = fun σ => g (x + ee a) σ - g x (swapCfg x (x + ee a) σ) := rfl
  rw [hhopeq] at hhop ⊢
  generalize hye : x + ee a = y at *
  have hnb : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1 := Or.inl hye.symm
  set i := cellIdx l v x with hi
  set i' := cellIdx l v y with hi'
  have hA := WeakExchange.Flex.cell_card_bounds l (by omega) (by omega) v x x (insert x Y) (by
    intro w hw hwc; rcases mem_insert.mp hw with h | h; exact h; exact absurd hwc (hY w h).1)
  have hA' := WeakExchange.Flex.cell_card_bounds l (by omega) (by omega) v y y (insert y Y) (by
    intro w hw hwc; rcases mem_insert.mp hw with h | h; exact h; exact absurd hwc (hY w h).2)
  rw [← hi] at hA; rw [← hi'] at hA'
  set A := cellSites (cellIdx l v) (insert x Y) i with hAdef
  set A' := cellSites (cellIdx l v) (insert y Y) i' with hAdef'
  have hl2 : 25 ≤ l ^ 2 := by nlinarith
  have hyA : y ∉ A := not_mem_cellSites_ne _ _ y _ (Ne.symm hc)
  have hyA' : y ∉ A' := not_mem_cellSites_self _ Y y _
  have hdisj : Disjoint A A' := disjoint_left.mpr fun z hz hz' =>
    hc ((mem_filter.mp hz).2.1.symm.trans (mem_filter.mp hz').2.1)
  have hyX : y ∉ insert x Y := by simp [hne, hy]
  have hunion : ∀ q ∈ A ∪ A', y ≠ q ∧ q ∉ insert x Y ∧ Near (4 * l) x q := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨-, h1, h2⟩ := mem_filter.mp h
      exact ⟨fun e => hyA (e ▸ h), h2, WeakExchange.Flex.near_own_cell l hl hL v x q h1⟩
    · obtain ⟨-, h1, h2⟩ := mem_filter.mp h
      refine ⟨fun e => hyA' (e ▸ h), ?_, WeakExchange.Flex.near_next_cell l hl hL v x y q a hnb h1⟩
      intro h3; rcases mem_insert.mp h3 with h4 | h4
      · exact hc (by rw [← h1, h4])
      · exact h2 (mem_insert_of_mem h4)
  have hS1 : ∑ q ∈ A, HubbardDoping.Spin.pairE y q (g x) ≤ sitePairs l Y x y (g x) :=
    sum_le_sitePairs l Y _ x y (g x) hyX fun q hq => hunion q (mem_union_left _ hq)
  have hS2 : pairSum (A ∪ A') (g x) ≤ nearPairs l Y x (g x) :=
    sum_le_nearPairs l Y (A ∪ A') x (g x) fun q hq => (hunion q hq).2
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  set m := l ^ 2 - 1 with hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2m : (l : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : l ^ 2 ≤ 2 * m)
  set E : ℝ := 40000 * ((sitePairs l Y x y (g x) + sqn (g x)) / (l : ℝ) ^ 4 + nearPairs l Y x (g x) / (l : ℝ) ^ 6) with hE
  have hE0 : 0 ≤ E := by positivity
  have hscale : 5000 * ((∑ q ∈ A, HubbardDoping.Spin.pairE y q (g x) + sqn (g x)) / (m : ℝ) ^ 2 +
      pairSum (A ∪ A') (g x) / (m : ℝ) ^ 3) ≤ E := by
    have r1 : 1 / (m : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by rw [div_le_div_iff₀ hm0 hl0]; linarith
    have r2 : 1 / (m : ℝ) ^ 2 ≤ 4 / (l : ℝ) ^ 4 := by
      calc 1 / (m : ℝ) ^ 2 = (1 / (m : ℝ)) ^ 2 := by rw [div_pow, one_pow]
        _ ≤ (2 / (l : ℝ) ^ 2) ^ 2 := by gcongr
        _ = _ := by rw [div_pow, ← pow_mul]; norm_num
    have r3 : 1 / (m : ℝ) ^ 3 ≤ 8 / (l : ℝ) ^ 6 := by
      calc 1 / (m : ℝ) ^ 3 = (1 / (m : ℝ)) ^ 3 := by rw [div_pow, one_pow]
        _ ≤ (2 / (l : ℝ) ^ 2) ^ 3 := by gcongr
        _ = _ := by rw [div_pow, ← pow_mul]; norm_num
    have hf1 : 0 ≤ ∑ q ∈ A, HubbardDoping.Spin.pairE y q (g x) := sum_nonneg fun q _ => HubbardPlane.walk_pairE_nonneg _ _ _
    have hpn := pairSum_nonneg (A ∪ A') (g x)
    have s1 : (∑ q ∈ A, HubbardDoping.Spin.pairE y q (g x) + sqn (g x)) / (m : ℝ) ^ 2 ≤
        4 * ((sitePairs l Y x y (g x) + sqn (g x)) / (l : ℝ) ^ 4) := by
      calc _ = (∑ q ∈ A, HubbardDoping.Spin.pairE y q (g x) + sqn (g x)) * (1 / (m : ℝ) ^ 2) := by ring
        _ ≤ (sitePairs l Y x y (g x) + sqn (g x)) * (4 / (l : ℝ) ^ 4) := by gcongr
        _ = _ := by ring
    have s2 : pairSum (A ∪ A') (g x) / (m : ℝ) ^ 3 ≤ 8 * (nearPairs l Y x (g x) / (l : ℝ) ^ 6) := by
      calc _ = pairSum (A ∪ A') (g x) * (1 / (m : ℝ) ^ 3) := by ring
        _ ≤ nearPairs l Y x (g x) * (8 / (l : ℝ) ^ 6) := by gcongr
        _ = _ := by ring
    have s3 : 0 ≤ (sitePairs l Y x y (g x) + sqn (g x)) / (l : ℝ) ^ 4 := by positivity
    rw [hE]; linarith
  have hφ : MeasurableSet {q : Label (T2 L) × Label (T2 L) | HubbardTexture.FewIn A q.1 ∧ HubbardTexture.FewIn A' q.2} :=
    ((HubbardTexture.measurable_fewIn A).preimage measurable_fst).inter ((HubbardTexture.measurable_fewIn A').preimage measurable_snd)
  have hT : insert y (A ∪ A') = cellSites (cellIdx l v) (insert x Y) i ∪ cellSites (cellIdx l v) (insert x Y) i' := by
    have := cellSites_insert_own (cellIdx l v) Y y x (Ne.symm hc) hy
    rw [hi', this, union_insert]
  have hdiff : Dummy (insert y Y) (fun σ => g y σ - g x (swapCfg x y σ)) := fun σ hσ => by
    have h1 := hg.2 y σ hσ
    have h2 := dummy_swap_insert Y x y hx (g x) (hg.2 x) σ hσ
    simp only at h2; simp only [h1, h2, sub_self]
  have h5 := integral_two_cells (cellIdx l v) (insert x Y) _ (g x) (hg.2 x) i i' hc hT (lowWallVec' A A' y)
    (fun σ => (measurable_lowWallVec A A' y σ).2) (bounded_lowWallVec A A' y).2
    (fun p p' σ τ h => (lowWallVec_congr A A' y p p' σ τ h).2) (fun p p' => HubbardTexture.FewIn A p ∧ HubbardTexture.FewIn A' p') hφ
  have hlint : ∫⁻ q : Label (T2 L) × Label (T2 L), ENNReal.ofReal (if HubbardTexture.FewIn A q.1 ∧ HubbardTexture.FewIn A' q.2 then
      partNorm (insert y (A ∪ A')) (lowWallVec' A A' y q.1 q.2) (g x) else 0)
        ∂(labelMeasure _).prod (labelMeasure _) ≤ ENNReal.ofReal E :=
    (low_wall_error' A A' y m (g x) hdisj hyA hyA' (by omega) hA.2.2.1 hA'.2.2.1).trans
      (ENNReal.ofReal_le_ofReal hscale)
  have hm_pn : Measurable fun q : Label (T2 L) × Label (T2 L) => if HubbardTexture.FewIn A q.1 ∧ HubbardTexture.FewIn A' q.2 then
      partNorm (insert y (A ∪ A')) (lowWallVec' A A' y q.1 q.2) (g x) else 0 :=
    Measurable.ite hφ (HubbardTexture.measurable_partNorm_fun _ (fun q : Label (T2 L) × Label (T2 L) => lowWallVec' A A' y q.1 q.2)
      (fun σ => (measurable_lowWallVec A A' y σ).2) (g x)) measurable_const
  have h6 := (HubbardTexture.integral_of_lintegral _ _ hm_pn (fun q => by
    split_ifs; exact HubbardTexture.partNorm_nn _ _ _; exact le_rfl) E hE0 hlint).2
  have k1 : Integrable (fun ω => if HubbardTexture.FewIn A (ω i) ∧ HubbardTexture.FewIn A' (ω i') then
      ‖∑ σ : Cfg (T2 L), conj (lowWallVec' A A' y (ω i) (ω i') σ *
        ∏ k ∈ (univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ‖ ^ 2 else 0)
      (allMeasure _ _) :=
    h5.1.congr (Filter.Eventually.of_forall fun ω => by
      by_cases hω : HubbardTexture.FewIn A (ω i) ∧ HubbardTexture.FewIn A' (ω i')
      · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
      · exact (ite_eq_right hω).trans (ite_eq_right hω).symm)
  have k2 : ∫ ω, (if HubbardTexture.FewIn A (ω i) ∧ HubbardTexture.FewIn A' (ω i') then
      ‖∑ σ : Cfg (T2 L), conj (lowWallVec' A A' y (ω i) (ω i') σ *
        ∏ k ∈ (univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ‖ ^ 2 else 0)
      ∂allMeasure _ _ ≤ E := by
    refine le_trans (le_of_eq ?_) h6
    refine Eq.trans ?_ (h5.2.trans ?_)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        by_cases hω : HubbardTexture.FewIn A (ω i) ∧ HubbardTexture.FewIn A' (ω i')
        · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
        · exact (ite_eq_right hω).trans (ite_eq_right hω).symm)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
        by_cases hω : HubbardTexture.FewIn A q.1 ∧ HubbardTexture.FewIn A' q.2
        · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
        · exact (ite_eq_right hω).trans (ite_eq_right hω).symm)
  have hphm : Measurable fun ω : T2 L → Label (T2 L) => bondPhase l v ω a x := by
    simp only [hphase]
    exact measurable_pair_apply (fun p => wallPhase (dirVec p.1.1) (dirVec p.2.1)) measurable_wallPhase i i'
  have hIv : ∀ j, (i' j).val < num l L := fun j => cellIdx_val_lt l (by omega) (by omega) v y j
  obtain ⟨n1, n2⟩ := noise_restricted l hl (by omega) v Y y i' hIv _ hdiff
    (fun ω => CalmBond l v Y ω a x) hW (fun ω h => by
      have hf2 := h.2.2.2.2.2
      rw [hye, ← hi'] at hf2
      exact ⟨fun z hz => (hY z hz).2, by omega⟩)
  have hfm : Measurable fun ω => if CalmBond l v Y ω a x then
      ‖nAmp l v Y g ω i' y - bondPhase l v ω a x * nAmp l v Y g ω i' x‖ ^ 2 else 0 :=
    Measurable.ite hW (((measurable_nAmp l v Y g i' y).sub (hphm.mul (measurable_nAmp l v Y g i' x))).norm.pow_const 2)
      measurable_const
  have hle' : ∀ ω, CalmBond l v Y ω a x → ‖(nAmp l v Y g ω i' y - bondPhase l v ω a x * nAmp l v Y g ω i' x) -
      ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) i')) i' ω
        (fun σ => g y σ - g x (swapCfg x y σ))‖ ^ 2 ≤
      if HubbardTexture.FewIn A (ω i) ∧ HubbardTexture.FewIn A' (ω i') then ‖∑ σ : Cfg (T2 L), conj (lowWallVec' A A' y (ω i) (ω i') σ *
        ∏ k ∈ (univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ‖ ^ 2 else 0 := by
    intro ω h
    obtain ⟨-, b1, b2, -, f1, f2⟩ := h
    unfold Flipped at b1 b2
    rw [← hi] at b1 f1
    rw [hye, ← hi'] at b2 f2
    by_cases hy1 : y ∈ (ω i).2
    · have z : ∀ (X : Finset (T2 L)) (Ψ : Cfg (T2 L) → ℂ),
          ampF (cellIdx l v) X (lowVec (cellSites (cellIdx l v) X i')) i' ω Ψ = 0 := fun X Ψ =>
        ampF_zero (cellIdx l v) ω X i' i Ψ fun hsub => hc (mem_filter.mp (hsub hy1)).2.1.symm
      have z1 : nAmp l v Y g ω i' y = 0 := z _ _
      have z2 : nAmp l v Y g ω i' x = 0 := z _ _
      rw [z1, z2, z _ _]; simp; split_ifs <;> positivity
    rw [ampF_sub]
    have hhop2 := hop_error_two (cellIdx l v) Y x y hc hx hy ω b1 hy1 (g x)
    have e1 : nAmp l v Y g ω i' y - bondPhase l v ω a x * nAmp l v Y g ω i' x -
        (ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) i')) i' ω (g y) -
          ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) i')) i' ω (fun σ => g x (swapCfg x y σ))) =
        ∑ σ : Cfg (T2 L), conj (lowWallVec' A A' y (ω i) (ω i') σ *
          ∏ k ∈ (univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ := by
      rw [← hhop2, hphase]
      change ampF (cellIdx l v) (insert y Y) _ i' ω (g y) - _ * ampF (cellIdx l v) (insert x Y) _ i' ω (g x) - _ = _
      ring
    rw [e1]
    by_cases hB : (ω i).2 ⊆ A
    · by_cases hB' : (ω i').2 ⊆ A'
      · rw [ite_eq_left ⟨⟨hB, f1.trans hA.2.2.1⟩, ⟨hB', f2.trans hA'.2.2.1⟩⟩]
      · have z1 : ∀ Ψ, ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) i')) i' ω Ψ = 0 :=
          fun Ψ => ampF_zero (cellIdx l v) ω (insert y Y) i' i' Ψ hB'
        have z2 : ∀ Ψ, ampF (cellIdx l v) (insert x Y) (lowVec (cellSites (cellIdx l v) (insert x Y) i')) i' ω Ψ = 0 :=
          fun Ψ => ampF_zero (cellIdx l v) ω (insert x Y) i' i' Ψ fun hsub => hB' fun w hw => by
            have := hsub hw
            rw [hi', cellSites_insert_own (cellIdx l v) Y y x (Ne.symm hc) hy] at this
            exact (mem_insert.mp this).resolve_left fun e => b2 (e ▸ hw)
        rw [← hhop2, z1, z2]; simp only [mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        split_ifs <;> positivity
    · have z2 : ∀ Ψ, ampF (cellIdx l v) (insert x Y) (lowVec (cellSites (cellIdx l v) (insert x Y) i')) i' ω Ψ = 0 :=
        fun Ψ => ampF_zero (cellIdx l v) ω (insert x Y) i' i Ψ hB
      have z1 : ∀ Ψ, ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) i')) i' ω Ψ = 0 :=
        fun Ψ => ampF_zero (cellIdx l v) ω (insert y Y) i' i Ψ fun hsub => hB fun w hw => by
          have := hsub hw
          rw [hi, cellSites_insert_own (cellIdx l v) Y x y hc hx] at this
          exact (mem_insert.mp this).resolve_left fun e => b1 (e ▸ hw)
      rw [← hhop2, z1, z2]; simp only [mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      split_ifs <;> positivity
  obtain ⟨r1, r2⟩ := two_parts (allMeasure _ _) (fun ω => CalmBond l v Y ω a x) _ _ _ hfm n1 k1
    (fun ω => by split_ifs <;> positivity) hle' _ _ n2 k2
  refine ⟨r1, r2.trans ?_⟩
  have t1 : 4 / (l : ℝ) ^ 2 * sqn (fun σ => g y σ - g x (swapCfg x y σ)) =
      4 * (sqn (fun σ => g y σ - g x (swapCfg x y σ)) / (l : ℝ) ^ 2) := by ring
  have t2 : 0 ≤ sqn (fun σ => g y σ - g x (swapCfg x y σ)) / (l : ℝ) ^ 2 := by positivity
  rw [t1, hE]; linarith

omit [Mesh] in
open Classical in
/-- Sum of `noise_bond_area` over `v, Y, a, x`. -/
theorem noiseBondArea_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (f : Fam L),
    5 ≤ l → C * l ≤ L → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y a, Integrable (fun ω => ∑ x : T2 L, if CalmBond l v Y ω a x then
      ‖nAmp l v Y (f Y) ω (cellIdx l v (x + ee a)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y (f Y) ω (cellIdx l v (x + ee a)) x‖ ^ 2 else 0) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∫ ω, (∑ x : T2 L, if CalmBond l v Y ω a x then
      ‖nAmp l v Y (f Y) ω (cellIdx l v (x + ee a)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y (f Y) ω (cellIdx l v (x + ee a)) x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (1 / (l : ℝ) * kinG f + holeG f / (l : ℝ) ^ 5)) := by
  obtain ⟨D, hD, hred⟩ := loop_pair_sumsG loopG
  refine ⟨240000 * (D + 1) + 16, by positivity, ?_⟩
  intro _ L _ l f hl hCL hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hLD : D * l ≤ L := by nlinarith
  have hK := kinG_nonneg f
  have hH := holeG_nonneg f
  have each := fun v Y a x => noise_bond_area l hl hL16 v Y (f Y) (hf Y) a x
  refine ⟨fun v Y a => integrable_finsetSum _ fun x _ => (each v Y a x).1, ?_⟩
  let T : Finset (T2 L) → Fin 2 → T2 L → ℝ := fun Y a x =>
    80000 * (sqn (hopVec (f Y) a x) / (l : ℝ) ^ 2 +
      (sitePairs l Y x (x + ee a) (f Y x) + sqn (f Y x)) / (l : ℝ) ^ 4 +
      nearPairs l Y x (f Y x) / (l : ℝ) ^ 6)
  have hT0 : ∀ Y a x, 0 ≤ T Y a x := fun Y a x => by
    have := sitePairs_nonneg_aux l Y x (x + ee a) (f Y x)
    have := nearPairs_nonneg_aux l Y x (f Y x)
    have := sqn_nonneg_aux (f Y x)
    have := sqn_nonneg_aux (hopVec (f Y) a x)
    dsimp [T]; positivity
  obtain ⟨h1, -, h3⟩ := hred L l (fun _ _ => 1) f hl hLD hf
  have hTs : ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L, T Y a x ≤
      80000 * ((1 + 3 * D) * kinG f + 2 * holeG f / (l : ℝ) ^ 4) := by
    have he : ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L, T Y a x =
        80000 * (kinG f / (l : ℝ) ^ 2 +
          ((∑ Y, ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) + 2 * holeG f) / (l : ℝ) ^ 4 +
          2 * (∑ Y, ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 6) := by
      simp only [T, ← mul_sum, sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, kinG, holeG]
      push_cast; ring
    rw [he]
    have b0 : kinG f / (l : ℝ) ^ 2 ≤ kinG f := by
      have : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
      exact div_le_self hK this
    have b1 : (∑ Y, ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) / (l : ℝ) ^ 4 ≤ D * kinG f := by
      rw [div_le_iff₀ (by positivity)]
      exact h1.trans (le_of_eq (by ring))
    have b2 : 2 * (∑ Y, ∑ x, nearPairs l Y x (f Y x)) / (l : ℝ) ^ 6 ≤ 2 * D * kinG f := by
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (le_of_eq (by ring))
    have eadd : ((∑ Y, ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) + 2 * holeG f) / (l : ℝ) ^ 4 =
        (∑ Y, ∑ a, ∑ x, sitePairs l Y x (x + ee a) (f Y x)) / (l : ℝ) ^ 4 + 2 * holeG f / (l : ℝ) ^ 4 := by
      rw [add_div]
    rw [eadd]
    linarith
  calc ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∫ ω, _ ∂allMeasure _ _
      ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L,
          if cellIdx l v x = cellIdx l v (x + ee a) then 0 else T Y a x := by
        refine sum_le_sum fun v _ => sum_le_sum fun Y _ => sum_le_sum fun a _ => ?_
        rw [integral_finsetSum _ fun x _ => (each v Y a x).1]
        exact sum_le_sum fun x _ => (each v Y a x).2
    _ ≤ (L : ℝ) ^ 2 / (l : ℝ) * ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L, T Y a x :=
        wall_mean (by omega) (by omega) T hT0
    _ ≤ (L : ℝ) ^ 2 / (l : ℝ) * (80000 * ((1 + 3 * D) * kinG f + 2 * holeG f / (l : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left hTs (by positivity)
    _ = (L : ℝ) ^ 2 * (80000 * (1 + 3 * D) * (1 / (l : ℝ) * kinG f) + 160000 * (holeG f / (l : ℝ) ^ 5)) := by
        have : (l : ℝ) ≠ 0 := by linarith
        field_simp; ring
    _ ≤ (L : ℝ) ^ 2 * ((240000 * (D + 1) + 16) * (1 / (l : ℝ) * kinG f + holeG f / (l : ℝ) ^ 5)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h1' : 0 ≤ 1 / (l : ℝ) * kinG f := by positivity
        have h2' : 0 ≤ holeG f / (l : ℝ) ^ 5 := by positivity
        nlinarith

omit [Mesh] in
/-- Fixed-position `pairAt` sum over `v, Y`: `≤ L² * C * l³ * kinG f`. -/
theorem pairAt_pos_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (f : Fam L)
    (a : Fin 2) (T : ℕ → ℕ), 5 ≤ l → C * l ≤ L → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y, Integrable (fun ω => ∑ x : T2 L,
      if cellPos l v a x = T (cellIdx l v x a).val then pairAt l v Y (f Y) ω x else 0) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ x : T2 L,
      if cellPos l v a x = T (cellIdx l v x a).val then pairAt l v Y (f Y) ω x else 0) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (l : ℝ) ^ 3 * kinG f) := by
  obtain ⟨D, hD, H⟩ := long_hopG loopG
  refine ⟨100 * D + 16, by positivity, ?_⟩
  intro _ L _ l f a T hl hCL hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hK := kinG_nonneg f
  have hpair_x : ∀ v Y x, Integrable (fun ω => pairAt l v Y (f Y) ω x) (allMeasure _ _) ∧
      ∫ ω, pairAt l v Y (f Y) ω x ∂allMeasure _ _ ≤
        ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) := by
    intro v Y x
    classical
    have each : ∀ x', Integrable (fun ω => if cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧
        ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then ‖amplAt l v Y (f Y) ω x' - amplAt l v Y (f Y) ω x‖ ^ 2 else 0)
        (allMeasure _ _) ∧
        ∫ ω, (if cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
          ‖amplAt l v Y (f Y) ω x' - amplAt l v Y (f Y) ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
          if Near (2 * l) x x' then sqn (HubbardPlane.longHop (f Y) x x') else 0 := by
      intro x'
      by_cases hc : cellIdx l v x = cellIdx l v x'
      · by_cases hn : Near (2 * l) x x'
        · simp only [hc, hn, true_and, ite_true]
          exact label_long_hop l v Y (f Y) (hf Y) x x' hc
        · simp [hn]
      · simp only [hc, false_and, ite_false, integral_zero]
        exact ⟨integrable_zero _ _ _, by split_ifs; exact sqnG_nonneg _; exact le_rfl⟩
    unfold pairAt
    refine ⟨integrable_finsetSum _ fun x' _ => (each x').1, ?_⟩
    rw [integral_finsetSum _ fun x' _ => (each x').1]
    exact (sum_le_sum fun x' _ => (each x').2).trans
      (sum_near_le (2 * l) x (fun x' => sqn (HubbardPlane.longHop (f Y) x x')) fun _ => sqnG_nonneg _)
  have hi : ∀ v Y x, Integrable (fun ω => if cellPos l v a x = T (cellIdx l v x a).val then
      pairAt l v Y (f Y) ω x else 0) (allMeasure _ _) := fun v Y x => by
    by_cases hp : cellPos l v a x = T (cellIdx l v x a).val
    · simp only [ite_eq_left hp]; exact (hpair_x v Y x).1
    · simp only [ite_eq_right hp]; exact integrable_zero _ _ _
  refine ⟨fun v Y => integrable_finsetSum _ fun x _ => hi v Y x, ?_⟩
  have hcnt : ∀ x : T2 L,
      ∑ v : T2 L, (if cellPos l v a x = T (cellIdx l v x a).val then (1 : ℝ) else 0) ≤ (L : ℝ) ^ 2 / (l : ℝ) := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (by linarith)]
    have hL_le : l ≤ L := by
      have h1 : (l : ℝ) ≤ L := by nlinarith
      exact_mod_cast h1
    have hc := count_pos (by omega : 1 ≤ l) hL_le a x T
    have hr : ((l * (univ.filter fun v : T2 L => cellPos l v a x = T (cellIdx l v x a).val).card : ℕ) : ℝ) ≤
        ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hr; linarith
  calc ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ x : T2 L,
        if cellPos l v a x = T (cellIdx l v x a).val then pairAt l v Y (f Y) ω x else 0) ∂allMeasure _ _
      ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x : T2 L,
          if cellPos l v a x = T (cellIdx l v x a).val then
            ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) else 0 := by
        refine sum_le_sum fun v _ => sum_le_sum fun Y _ => ?_
        rw [integral_finsetSum _ fun x _ => hi v Y x]
        refine sum_le_sum fun x _ => ?_
        by_cases hp : cellPos l v a x = T (cellIdx l v x a).val
        · simp only [ite_eq_left hp]; exact (hpair_x v Y x).2
        · simp only [ite_eq_right hp, integral_zero, le_rfl]
    _ = ∑ Y : Finset (T2 L), ∑ x : T2 L,
          (∑ v : T2 L, if cellPos l v a x = T (cellIdx l v x a).val then (1 : ℝ) else 0) *
          ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) := by
        rw [sum_comm]; refine sum_congr rfl fun Y _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun v _ => by split_ifs <;> simp
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * ∑ u ∈ offBox (2 * l), ∑ Y : Finset (T2 L), ∑ x : T2 L,
          sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) := by
        have h1 : ∑ Y : Finset (T2 L), ∑ x : T2 L,
            (∑ v : T2 L, if cellPos l v a x = T (cellIdx l v x a).val then (1 : ℝ) else 0) *
            ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) ≤
            ∑ Y : Finset (T2 L), ∑ x : T2 L,
              ((L : ℝ) ^ 2 / (l : ℝ)) * ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) :=
          sum_le_sum fun Y _ => sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_right (hcnt x) (sum_nonneg fun u _ => sqnG_nonneg _)
        refine h1.trans (le_of_eq ?_)
        simp only [← mul_sum]
        congr 1
        trans ∑ Y : Finset (T2 L), ∑ u ∈ offBox (2 * l), ∑ x : T2 L, sqn (HubbardPlane.longHop (f Y) x (x + tor2 u))
        · exact sum_congr rfl fun Y _ => sum_comm
        · exact sum_comm
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * ∑ _u ∈ offBox (2 * l), D * ((2 * l : ℕ) : ℝ) ^ 2 * kinG f := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (by positivity)
        exact H L (2 * l) (sg0 L) f u (by omega) (by push_cast; nlinarith) hf (mem_offBox.mp hu)
    _ = ((L : ℝ) ^ 2 / (l : ℝ)) * ((4 * (l : ℝ) + 1) ^ 2 * (4 * D * (l : ℝ) ^ 2 * kinG f)) := by
        rw [sum_const, card_offBox, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * ((5 * (l : ℝ)) ^ 2 * (4 * D * (l : ℝ) ^ 2 * kinG f)) := by
        gcongr; linarith
    _ = (L : ℝ) ^ 2 * (100 * D * (l : ℝ) ^ 3 * kinG f) := by
        have : (l : ℝ) ≠ 0 := by linarith
        field_simp; ring
    _ ≤ (L : ℝ) ^ 2 * ((100 * D + 16) * (l : ℝ) ^ 3 * kinG f) := by
        have : 0 ≤ (L : ℝ) ^ 2 * ((l : ℝ) ^ 3 * kinG f) := by positivity
        nlinarith

omit [Mesh] in
/-- Fixed-position `noiseAt` sum over `v, Y`: `≤ L² * C * l * kinG f`. -/
theorem noiseAt_pos_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (f : Fam L)
    (a : Fin 2) (T : ℕ → ℕ), 5 ≤ l → C * l ≤ L → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y, Integrable (fun ω => ∑ x : T2 L,
      if cellPos l v a x = T (cellIdx l v x a).val then noiseAt l v Y (f Y) a ω x else 0) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ x : T2 L,
      if cellPos l v a x = T (cellIdx l v x a).val then noiseAt l v Y (f Y) a ω x else 0) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (l : ℝ) * kinG f) := by
  obtain ⟨D, hD, H⟩ := long_hopG loopG
  refine ⟨1200 * D + 16, by positivity, ?_⟩
  intro _ L _ l f a T hl hCL hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hL4 : 4 * l ≤ L := by
    have : (4 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hK := kinG_nonneg f
  have hnoise_x : ∀ v Y x, Integrable (fun ω => noiseAt l v Y (f Y) a ω x) (allMeasure _ _) ∧
      ∫ ω, noiseAt l v Y (f Y) a ω x ∂allMeasure _ _ ≤
        12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) := by
    intro v Y x
    classical
    let S : Finset (T2 L) := {cellIdx l v x, nxtCell l (cellIdx l v x) a, prvCell l (cellIdx l v x) a}
    have hS : ∀ I ∈ S, ∀ j, (I j).val < num l L := by
      intro I hI
      have h1 := valid_cellIdx l (by omega) (by omega) v x
      simp only [S, mem_insert, mem_singleton] at hI
      rcases hI with rfl | rfl | rfl
      · exact h1
      · exact valid_nxt l (by omega) (by omega) _ a h1
      · exact valid_prv l (by omega) (by omega) _ a h1
    have each : ∀ x' I, I ∈ S →
        Integrable (fun ω => if (cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧
            ¬Flipped l v ω x ∧ ¬Flipped l v ω x') ∧ Calm l v Y ω I then
          ‖nAmp l v Y (f Y) ω I x' - nAmp l v Y (f Y) ω I x‖ ^ 2 else 0) (allMeasure _ _) ∧
        ∫ ω, (if (cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧
            ¬Flipped l v ω x ∧ ¬Flipped l v ω x') ∧ Calm l v Y ω I then
          ‖nAmp l v Y (f Y) ω I x' - nAmp l v Y (f Y) ω I x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
          if Near (2 * l) x x' then 4 / (l : ℝ) ^ 2 * sqn (HubbardPlane.longHop (f Y) x x') else 0 := by
      intro x' I hI
      by_cases hc : cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x'
      · rw [ite_eq_left hc.2]
        have hm : MeasurableSet {ω : T2 L → Label (T2 L) | (cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧
            ¬Flipped l v ω x ∧ ¬Flipped l v ω x') ∧ Calm l v Y ω I} :=
          (measurable_flips fun B => cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧
            x ∉ B (cellIdx l v x) ∧ x' ∉ B (cellIdx l v x')).inter (measurable_calm l v Y I)
        exact noise_long l hl hL4 v Y (f Y) (hf Y) I x x' (hS I hI) hc.1 _ hm fun ω h =>
          ⟨h.2, h.1.2.2.1, by have := h.1.2.2.2; unfold Flipped at this; rwa [hc.1]⟩
      · have hz : (fun ω => if (cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧
            ¬Flipped l v ω x ∧ ¬Flipped l v ω x') ∧ Calm l v Y ω I then
            ‖nAmp l v Y (f Y) ω I x' - nAmp l v Y (f Y) ω I x‖ ^ 2 else 0) = fun _ => 0 :=
          funext fun ω => ite_eq_right fun h => hc ⟨h.1.1, h.1.2.1⟩
        rw [hz, integral_zero]
        exact ⟨integrable_zero _ _ _, by split_ifs; exact mul_nonneg (by positivity) (sqnG_nonneg _); exact le_rfl⟩
    have heq : (fun ω => noiseAt l v Y (f Y) a ω x) = fun ω => ∑ x', ∑ I ∈ S,
        if (cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x') ∧ Calm l v Y ω I then
          ‖nAmp l v Y (f Y) ω I x' - nAmp l v Y (f Y) ω I x‖ ^ 2 else 0 := by
      funext ω; unfold noiseAt
      refine sum_congr rfl fun x' _ => ?_
      by_cases h : cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x'
      · rw [ite_eq_left h]
        refine sum_congr rfl fun I _ => by by_cases hI : Calm l v Y ω I <;> simp [h, hI]
      · rw [ite_eq_right h]; exact (sum_eq_zero fun I _ => ite_eq_right fun h' => h h'.1).symm
    rw [heq]
    have i1 : ∀ x' : T2 L, Integrable (fun ω => ∑ I ∈ S,
        if (cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x') ∧ Calm l v Y ω I then
          ‖nAmp l v Y (f Y) ω I x' - nAmp l v Y (f Y) ω I x‖ ^ 2 else 0) (allMeasure _ _) := fun x' =>
      integrable_finsetSum _ fun I hI => (each x' I hI).1
    refine ⟨integrable_finsetSum _ fun x' _ => i1 x', ?_⟩
    rw [integral_finsetSum _ fun x' _ => i1 x']
    have hx' : ∀ x' : T2 L, ∫ ω, (∑ I ∈ S,
        if (cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x') ∧ Calm l v Y ω I then
          ‖nAmp l v Y (f Y) ω I x' - nAmp l v Y (f Y) ω I x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
        if Near (2 * l) x x' then 12 / (l : ℝ) ^ 2 * sqn (HubbardPlane.longHop (f Y) x x') else 0 := by
      intro x'
      rw [integral_finsetSum _ fun I hI => (each x' I hI).1]
      refine (sum_le_sum fun I hI => (each x' I hI).2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hSc : (S.card : ℝ) ≤ 3 := by exact_mod_cast card_le_three
      split_ifs
      · have hnn : 0 ≤ 4 / (l : ℝ) ^ 2 * sqn (HubbardPlane.longHop (f Y) x x') :=
          mul_nonneg (by positivity) (sqnG_nonneg _)
        exact (mul_le_mul_of_nonneg_right hSc hnn).trans (le_of_eq (by ring))
      · rw [mul_zero]
    refine (sum_le_sum fun x' _ => hx' x').trans ?_
    rw [mul_sum]
    exact sum_near_le (2 * l) x (fun x' => 12 / (l : ℝ) ^ 2 * sqn (HubbardPlane.longHop (f Y) x x'))
      fun _ => mul_nonneg (by positivity) (sqnG_nonneg _)
  have hi : ∀ v Y x, Integrable (fun ω => if cellPos l v a x = T (cellIdx l v x a).val then
      noiseAt l v Y (f Y) a ω x else 0) (allMeasure _ _) := fun v Y x => by
    by_cases hp : cellPos l v a x = T (cellIdx l v x a).val
    · simp only [ite_eq_left hp]; exact (hnoise_x v Y x).1
    · simp only [ite_eq_right hp]; exact integrable_zero _ _ _
  refine ⟨fun v Y => integrable_finsetSum _ fun x _ => hi v Y x, ?_⟩
  have hcnt : ∀ x : T2 L,
      ∑ v : T2 L, (if cellPos l v a x = T (cellIdx l v x a).val then (1 : ℝ) else 0) ≤ (L : ℝ) ^ 2 / (l : ℝ) := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (by linarith)]
    have hc := count_pos (by omega : 1 ≤ l) (by omega : l ≤ L) a x T
    have hr : ((l * (univ.filter fun v : T2 L => cellPos l v a x = T (cellIdx l v x a).val).card : ℕ) : ℝ) ≤
        ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hr; linarith
  calc ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ x : T2 L,
        if cellPos l v a x = T (cellIdx l v x a).val then noiseAt l v Y (f Y) a ω x else 0) ∂allMeasure _ _
      ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x : T2 L,
          if cellPos l v a x = T (cellIdx l v x a).val then
            12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u)) else 0 := by
        refine sum_le_sum fun v _ => sum_le_sum fun Y _ => ?_
        rw [integral_finsetSum _ fun x _ => hi v Y x]
        refine sum_le_sum fun x _ => ?_
        by_cases hp : cellPos l v a x = T (cellIdx l v x a).val
        · simp only [ite_eq_left hp]; exact (hnoise_x v Y x).2
        · simp only [ite_eq_right hp, integral_zero, le_rfl]
    _ = ∑ Y : Finset (T2 L), ∑ x : T2 L,
          (∑ v : T2 L, if cellPos l v a x = T (cellIdx l v x a).val then (1 : ℝ) else 0) *
          (12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u))) := by
        rw [sum_comm]; refine sum_congr rfl fun Y _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun v _ => by split_ifs <;> simp
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * (12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox (2 * l), ∑ Y : Finset (T2 L), ∑ x : T2 L,
          sqn (HubbardPlane.longHop (f Y) x (x + tor2 u))) := by
        have h1 : ∑ Y : Finset (T2 L), ∑ x : T2 L,
            (∑ v : T2 L, if cellPos l v a x = T (cellIdx l v x a).val then (1 : ℝ) else 0) *
            (12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u))) ≤
            ∑ Y : Finset (T2 L), ∑ x : T2 L,
              ((L : ℝ) ^ 2 / (l : ℝ)) * (12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox (2 * l), sqn (HubbardPlane.longHop (f Y) x (x + tor2 u))) :=
          sum_le_sum fun Y _ => sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_right (hcnt x) (mul_nonneg (by positivity) (sum_nonneg fun u _ => sqnG_nonneg _))
        refine h1.trans (le_of_eq ?_)
        simp only [← mul_sum]
        congr 1; congr 1
        trans ∑ Y : Finset (T2 L), ∑ u ∈ offBox (2 * l), ∑ x : T2 L, sqn (HubbardPlane.longHop (f Y) x (x + tor2 u))
        · exact sum_congr rfl fun Y _ => sum_comm
        · exact sum_comm
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * (12 / (l : ℝ) ^ 2 * ∑ _u ∈ offBox (2 * l), D * ((2 * l : ℕ) : ℝ) ^ 2 * kinG f) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (by positivity)) (by positivity)
        exact H L (2 * l) (sg0 L) f u (by omega) (by push_cast; nlinarith) hf (mem_offBox.mp hu)
    _ = ((L : ℝ) ^ 2 / (l : ℝ)) * (12 / (l : ℝ) ^ 2 * ((4 * (l : ℝ) + 1) ^ 2 * (4 * D * (l : ℝ) ^ 2 * kinG f))) := by
        rw [sum_const, card_offBox, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * (12 / (l : ℝ) ^ 2 * ((5 * (l : ℝ)) ^ 2 * (4 * D * (l : ℝ) ^ 2 * kinG f))) := by
        gcongr; linarith
    _ = (L : ℝ) ^ 2 * (1200 * D * (l : ℝ) * kinG f) := by
        have : (l : ℝ) ≠ 0 := by linarith
        field_simp; ring
    _ ≤ (L : ℝ) ^ 2 * ((1200 * D + 16) * (l : ℝ) * kinG f) := by
        have : 0 ≤ (L : ℝ) ^ 2 * ((l : ℝ) * kinG f) := by positivity
        nlinarith

omit [Mesh] in
open Classical in
/-- Shifted `broadE` sum with one added flip at `sh a m x`: bounded by `GainBroad.broad_mean`. -/
theorem broadShift_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l m : ℕ) (κ : ℝ) (f : Fam L),
    8 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y a, Integrable (fun ω => ∑ x : T2 L,
      if ¬Flipped l v ω (sh a m x) then broadE κ l v Y (f Y) (addFlip l v ω (sh a m x)) a x else 0) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∫ ω, (∑ x : T2 L,
      if ¬Flipped l v ω (sh a m x) then broadE κ l v Y (f Y) (addFlip l v ω (sh a m x)) a x else 0) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f + holeG f / (l : ℝ) ^ 5)) := by
  obtain ⟨Cb, hCb, hbroad⟩ := broad_mean
  obtain ⟨Cw, hCw, hweak⟩ := WeakExchange.Flex.weak_bond 2 (by norm_num)
  refine ⟨max Cb 16, by positivity, ?_⟩
  intro _ L _ l m κ f hl hCL hκ hκ1 hf
  have hlr : (8 : ℝ) ≤ l := by exact_mod_cast hl
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith [le_max_right Cb (16 : ℝ)]
    exact_mod_cast this
  have hLCb : Cb * l ≤ L := by nlinarith [le_max_left Cb (16 : ℝ)]
  have hb_int : ∀ v Y a x, Integrable (fun ω => broadE κ l v Y (f Y) ω a x) (allMeasure _ _) :=
    fun v Y a x => (hweak L l v κ Y (f Y) a x (by omega) hL16 hκ hκ1 (hf Y)).1
  have hsh := fun v Y a x => shift_le l v (sh a m x) (fun ω => broadE κ l v Y (f Y) ω a x)
    (fun ω => by unfold broadE; split_ifs <;> positivity) (hb_int v Y a x)
  refine ⟨fun v Y a => integrable_finsetSum _ fun x _ => (hsh v Y a x).1, ?_⟩
  calc ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∫ ω, _ ∂allMeasure _ _
      = ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L,
          ∫ ω, (if ¬Flipped l v ω (sh a m x) then broadE κ l v Y (f Y) (addFlip l v ω (sh a m x)) a x else 0) ∂allMeasure _ _ :=
        sum_congr rfl fun v _ => sum_congr rfl fun Y _ => sum_congr rfl fun a _ =>
          integral_finsetSum _ fun x _ => (hsh v Y a x).1
    _ ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L,
          ∫ ω, broadE κ l v Y (f Y) ω a x ∂allMeasure _ _ :=
        sum_le_sum fun v _ => sum_le_sum fun Y _ => sum_le_sum fun a _ => sum_le_sum fun x _ => (hsh v Y a x).2
    _ ≤ (L : ℝ) ^ 2 * (Cb * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f + holeG f / (l : ℝ) ^ 5)) :=
        hbroad L l κ f hl hLCb hκ hκ1 hf
    _ ≤ (L : ℝ) ^ 2 * (max Cb 16 * ((κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f + holeG f / (l : ℝ) ^ 5)) := by
        have hK := kinG_nonneg f; have hH := holeG_nonneg f
        have hnn : 0 ≤ (κ ^ 2 * (l : ℝ) + 1 / (l : ℝ)) * kinG f + holeG f / (l : ℝ) ^ 5 := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn) (sq_nonneg _)

open Classical in
/-- Shifted free-bond energy at a fixed position `T` with one added flip at `sh a m x`. -/
lemma freeShift_pos_sum {L : ℕ} [NeZero L] (l m : ℕ) (hl : 5 ≤ l) (hL : 4 * l ≤ L) (f : Fam L)
    (hf : ∀ Y, IsHoleFamily Y (f Y)) (a : Fin 2) (T : ℕ → ℕ) :
    (∀ v Y, Integrable (fun ω => ∑ x : T2 L,
      if cellPos l v a x = T (cellIdx l v x a).val ∧ ¬Flipped l v ω (sh a m x) ∧
          freeBond l v (addFlip l v ω (sh a m x)) a x then
        ‖amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) (x + ee a) -
          amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) x‖ ^ 2 else 0) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ x : T2 L,
      if cellPos l v a x = T (cellIdx l v x a).val ∧ ¬Flipped l v ω (sh a m x) ∧
          freeBond l v (addFlip l v ω (sh a m x)) a x then
        ‖amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) (x + ee a) -
          amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 / (l : ℝ) * kinG f := by
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hF : ∀ v Y x, Integrable (fun ω => if freeBond l v ω a x then
        ‖amplAt l v Y (f Y) ω (x + ee a) - amplAt l v Y (f Y) ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if freeBond l v ω a x then
        ‖amplAt l v Y (f Y) ω (x + ee a) - amplAt l v Y (f Y) ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
        sqn (hopVec (f Y) a x) := by
    intro v Y x
    obtain ⟨h1, h2⟩ := free_bond l (by omega) (by omega) v Y (f Y) (hf Y) a x
    have e : (fun ω => if freeBond l v ω a x then
        ‖amplAt l v Y (f Y) ω (x + Pi.single a 1) - bondPhase l v ω a x * amplAt l v Y (f Y) ω x‖ ^ 2 else 0) =
        fun ω => if freeBond l v ω a x then
          ‖amplAt l v Y (f Y) ω (x + ee a) - amplAt l v Y (f Y) ω x‖ ^ 2 else 0 := by
      funext ω
      by_cases hf' : freeBond l v ω a x
      · have hp : bondPhase l v ω a x = 1 := by unfold bondPhase; exact ite_eq_left hf'.1
        rw [ite_eq_left hf', ite_eq_left hf', hp, one_mul]
      · rw [ite_eq_right hf', ite_eq_right hf']
    rw [← e]
    refine ⟨h1, h2.trans ?_⟩
    split_ifs; exact le_rfl; exact sqn_nonneg_aux _
  have hsh := fun v Y x => shift_le l v (sh a m x)
    (fun ω => if freeBond l v ω a x then ‖amplAt l v Y (f Y) ω (x + ee a) - amplAt l v Y (f Y) ω x‖ ^ 2 else 0)
    (fun ω => by split_ifs <;> positivity) (hF v Y x).1
  have hi : ∀ v Y x, Integrable (fun ω =>
      if cellPos l v a x = T (cellIdx l v x a).val ∧ ¬Flipped l v ω (sh a m x) ∧
          freeBond l v (addFlip l v ω (sh a m x)) a x then
        ‖amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) (x + ee a) -
          amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) x‖ ^ 2 else 0) (allMeasure _ _) := by
    intro v Y x
    by_cases hp : cellPos l v a x = T (cellIdx l v x a).val
    · refine (hsh v Y x).1.congr (Filter.Eventually.of_forall fun ω => ?_)
      by_cases h1 : ¬Flipped l v ω (sh a m x)
      · by_cases h2 : freeBond l v (addFlip l v ω (sh a m x)) a x
        · simp [hp, h1, h2]
        · simp [hp, h1, h2]
      · simp [hp, h1]
    · have : (fun ω => if cellPos l v a x = T (cellIdx l v x a).val ∧ ¬Flipped l v ω (sh a m x) ∧
          freeBond l v (addFlip l v ω (sh a m x)) a x then
          ‖amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) (x + ee a) -
            amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) x‖ ^ 2 else (0 : ℝ)) = fun _ => 0 :=
        funext fun ω => ite_eq_right fun h => hp h.1
      rw [this]; exact integrable_zero _ _ _
  refine ⟨fun v Y => integrable_finsetSum _ fun x _ => hi v Y x, ?_⟩
  have hcnt : ∀ x : T2 L,
      ∑ v : T2 L, (if cellPos l v a x = T (cellIdx l v x a).val then (1 : ℝ) else 0) ≤ (L : ℝ) ^ 2 / (l : ℝ) := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (by linarith)]
    have hc := count_pos (by omega : 1 ≤ l) (by omega : l ≤ L) a x T
    have hr : ((l * (univ.filter fun v : T2 L => cellPos l v a x = T (cellIdx l v x a).val).card : ℕ) : ℝ) ≤
        ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hr; linarith
  calc ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, _ ∂allMeasure _ _
      ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ x : T2 L,
          if cellPos l v a x = T (cellIdx l v x a).val then sqn (hopVec (f Y) a x) else 0 := by
        refine sum_le_sum fun v _ => sum_le_sum fun Y _ => ?_
        rw [integral_finsetSum _ fun x _ => hi v Y x]
        refine sum_le_sum fun x _ => ?_
        by_cases hp : cellPos l v a x = T (cellIdx l v x a).val
        · rw [ite_eq_left hp]
          have heq : (fun ω => if cellPos l v a x = T (cellIdx l v x a).val ∧ ¬Flipped l v ω (sh a m x) ∧
              freeBond l v (addFlip l v ω (sh a m x)) a x then
              ‖amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) (x + ee a) -
                amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) x‖ ^ 2 else (0 : ℝ)) =
              fun ω => if ¬Flipped l v ω (sh a m x) then
                (if freeBond l v (addFlip l v ω (sh a m x)) a x then
                  ‖amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) (x + ee a) -
                    amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) x‖ ^ 2 else 0) else 0 :=
            funext fun ω => by
              by_cases h1 : ¬Flipped l v ω (sh a m x)
              · by_cases h2 : freeBond l v (addFlip l v ω (sh a m x)) a x
                · simp [hp, h1, h2]
                · simp [hp, h1, h2]
              · simp [hp, h1]
          rw [heq]
          exact (hsh v Y x).2.trans (hF v Y x).2
        · have : (fun ω => if cellPos l v a x = T (cellIdx l v x a).val ∧ ¬Flipped l v ω (sh a m x) ∧
              freeBond l v (addFlip l v ω (sh a m x)) a x then
              ‖amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) (x + ee a) -
                amplAt l v Y (f Y) (addFlip l v ω (sh a m x)) x‖ ^ 2 else (0 : ℝ)) = fun _ => 0 :=
            funext fun ω => ite_eq_right fun h => hp h.1
          rw [this, integral_zero, ite_eq_right hp]
    _ = ∑ Y : Finset (T2 L), ∑ x : T2 L,
          (∑ v : T2 L, if cellPos l v a x = T (cellIdx l v x a).val then (1 : ℝ) else 0) * sqn (hopVec (f Y) a x) := by
        rw [sum_comm]; refine sum_congr rfl fun Y _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun v _ => by split_ifs <;> simp
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * ∑ Y : Finset (T2 L), ∑ x : T2 L, sqn (hopVec (f Y) a x) := by
        have h1 : ∑ Y : Finset (T2 L), ∑ x : T2 L,
            (∑ v : T2 L, if cellPos l v a x = T (cellIdx l v x a).val then (1 : ℝ) else 0) * sqn (hopVec (f Y) a x) ≤
            ∑ Y : Finset (T2 L), ∑ x : T2 L, ((L : ℝ) ^ 2 / (l : ℝ)) * sqn (hopVec (f Y) a x) :=
          sum_le_sum fun Y _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hcnt x) (sqn_nonneg_aux _)
        exact h1.trans (le_of_eq (by simp only [← mul_sum]))
    _ ≤ (L : ℝ) ^ 2 / (l : ℝ) * kinG f := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold kinG
        refine sum_le_sum fun Y _ => ?_
        rw [Fin.sum_univ_two]
        have h0 : 0 ≤ ∑ x : T2 L, sqn (hopVec (f Y) 0 x) := sum_nonneg fun x _ => sqn_nonneg_aux _
        have h1' : 0 ≤ ∑ x : T2 L, sqn (hopVec (f Y) 1 x) := sum_nonneg fun x _ => sqn_nonneg_aux _
        fin_cases a
        · exact le_add_of_nonneg_right h1'
        · exact le_add_of_nonneg_left h0

open Classical in
/-- Single-offset noise change inside cell `I` for `I' = nxtCell I a`, from `s - ee a` to the wall site `x_w = sh a (2*b+2) (s - ee a)`. -/
def noiseStepAt (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (ω : T2 L → Label (T2 L)) (z : T2 L) : ℝ :=
  if cellPos l v a z = lenS l v a z - 2 * b - 3 ∧
      cellIdx l v z = cellIdx l v (sh a (2 * b + 2) z) ∧
      Calm l v Y ω (nxtCell l (cellIdx l v z) a) ∧
      ¬Flipped l v ω z ∧ ¬Flipped l v ω (sh a (2 * b + 2) z) then
    ‖nAmp l v Y g ω (nxtCell l (cellIdx l v z) a) (sh a (2 * b + 2) z) -
      nAmp l v Y g ω (nxtCell l (cellIdx l v z) a) z‖ ^ 2
  else 0

omit [Mesh] in
/-- Integrated sum of `noiseStepAt` over `v, Y, z`: bounded by `L² * C_b / l³ * kinG f`. -/
theorem noiseStep_pos_sum (b : ℕ) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (f : Fam L) (a : Fin 2),
      5 ≤ l → 2 * b + 4 ≤ l → C_b * (l : ℝ) ≤ L → (∀ Y, IsHoleFamily Y (f Y)) →
      (∀ v Y, Integrable (fun ω => ∑ z : T2 L, noiseStepAt b l v Y (f Y) a ω z) (allMeasure _ _)) ∧
      ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ z : T2 L, noiseStepAt b l v Y (f Y) a ω z) ∂allMeasure _ _ ≤
        (L : ℝ) ^ 2 * (C_b / (l : ℝ) ^ 3 * kinG f) := by
  obtain ⟨D, hD, H⟩ := long_hopG loopG
  refine ⟨4 * D * (2 * (b : ℝ) + 2) ^ 2 + 4 * D + 16, by positivity, ?_⟩
  intro _ L _ l f a hl hbl hCL hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hCb_ge_4 : 4 * D + 16 ≤ 4 * D * (2 * (b : ℝ) + 2) ^ 2 + 4 * D + 16 := by
    have : 0 ≤ 4 * D * (2 * (b : ℝ) + 2) ^ 2 := by positivity
    linarith
  have hL4 : 4 * l ≤ L := by
    have : (4 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hK := kinG_nonneg f
  let T : ℕ → ℕ := fun n => lenCell l L a.val n - 2 * b - 3
  have each : ∀ v Y z, Integrable (fun ω => noiseStepAt b l v Y (f Y) a ω z) (allMeasure _ _) ∧
      ∫ ω, noiseStepAt b l v Y (f Y) a ω z ∂allMeasure _ _ ≤
        if cellPos l v a z = T (cellIdx l v z a).val then
          4 / (l : ℝ) ^ 2 * sqn (HubbardPlane.longHop (f Y) z (z + tor2 (Pi.single a (2 * b + 2 : ℤ))))
        else 0 := by
    intro v Y z
    classical
    have hsh_eq : sh a (2 * b + 2) z = z + tor2 (Pi.single a (2 * b + 2 : ℤ)) := by
      funext j; by_cases hj : j = a
      · rw [hj]; simp [sh, tor2]
      · simp [sh, tor2, hj]
    by_cases hp : cellPos l v a z = T (cellIdx l v z a).val ∧ cellIdx l v z = cellIdx l v (sh a (2 * b + 2) z)
    · rw [ite_eq_left hp.1, ← hsh_eq]
      have hIv : ValidCell l (nxtCell l (cellIdx l v z) a) :=
        valid_nxt l (by omega) (by omega) _ a (valid_cellIdx l (by omega) (by omega) v z)
      have hm : MeasurableSet {ω : T2 L → Label (T2 L) |
          Calm l v Y ω (nxtCell l (cellIdx l v z) a) ∧ ¬Flipped l v ω z ∧ ¬Flipped l v ω (sh a (2 * b + 2) z)} :=
        (measurable_calm l v Y _).inter
          (measurable_flips fun B => z ∉ B (cellIdx l v z) ∧ sh a (2 * b + 2) z ∉ B (cellIdx l v (sh a (2 * b + 2) z)))
      have hn := noise_long l hl hL4 v Y (f Y) (hf Y) (nxtCell l (cellIdx l v z) a) z (sh a (2 * b + 2) z)
        hIv hp.2 _ hm fun ω h => ⟨h.1, h.2.1, by have := h.2.2; unfold Flipped at this; rwa [hp.2]⟩
      have heq : (fun ω => noiseStepAt b l v Y (f Y) a ω z) = fun ω =>
          if Calm l v Y ω (nxtCell l (cellIdx l v z) a) ∧ ¬Flipped l v ω z ∧ ¬Flipped l v ω (sh a (2 * b + 2) z) then
            ‖nAmp l v Y (f Y) ω (nxtCell l (cellIdx l v z) a) (sh a (2 * b + 2) z) -
              nAmp l v Y (f Y) ω (nxtCell l (cellIdx l v z) a) z‖ ^ 2 else 0 := by
        funext ω; unfold noiseStepAt
        change (if cellPos l v a z = T (cellIdx l v z a).val ∧ _ then _ else _) = _
        simp [hp.1, hp.2]
      rw [heq]; exact hn
    · have hz : (fun ω => noiseStepAt b l v Y (f Y) a ω z) = fun _ => 0 := by
        funext ω; unfold noiseStepAt
        exact ite_eq_right fun h => hp ⟨h.1, h.2.1⟩
      rw [hz, integral_zero]
      exact ⟨integrable_zero _ _ _, by split_ifs; exact mul_nonneg (by positivity) (sqnG_nonneg _); exact le_rfl⟩
  refine ⟨fun v Y => integrable_finsetSum _ fun z _ => (each v Y z).1, ?_⟩
  have hcnt : ∀ z : T2 L,
      ∑ v : T2 L, (if cellPos l v a z = T (cellIdx l v z a).val then (1 : ℝ) else 0) ≤ (L : ℝ) ^ 2 / (l : ℝ) := by
    intro z
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (by linarith)]
    have hc := count_pos (by omega : 1 ≤ l) (by omega : l ≤ L) a z T
    have hr : ((l * (univ.filter fun v : T2 L => cellPos l v a z = T (cellIdx l v z a).val).card : ℕ) : ℝ) ≤
        ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hr; linarith
  have hD_le : D * ((2 * b + 2 : ℕ) : ℝ) ≤ L := by
    have h1 : ((2 * b + 2 : ℕ) : ℝ) ≤ l := by exact_mod_cast (show 2 * b + 2 ≤ l by omega)
    nlinarith
  have hhop := H L (2 * b + 2) (sg0 L) f (Pi.single a (2 * b + 2 : ℤ)) (by omega) hD_le hf
    (fun j => by
      by_cases hj : j = a
      · rw [hj, Pi.single_eq_same, abs_of_nonneg (by positivity)]; push_cast; rfl
      · rw [Pi.single_eq_of_ne hj, abs_zero]; positivity)
  have htor : (fun j : Fin 2 => (((Pi.single a (2 * b + 2 : ℤ) : Fin 2 → ℤ) j : ℤ) : ZMod L)) =
      tor2 (Pi.single a (2 * b + 2 : ℤ)) := rfl
  rw [htor] at hhop
  calc ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ z : T2 L, noiseStepAt b l v Y (f Y) a ω z) ∂allMeasure _ _
      ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L,
          if cellPos l v a z = T (cellIdx l v z a).val then
            4 / (l : ℝ) ^ 2 * sqn (HubbardPlane.longHop (f Y) z (z + tor2 (Pi.single a (2 * b + 2 : ℤ)))) else 0 := by
        refine sum_le_sum fun v _ => sum_le_sum fun Y _ => ?_
        rw [integral_finsetSum _ fun z _ => (each v Y z).1]
        exact sum_le_sum fun z _ => (each v Y z).2
    _ = ∑ Y : Finset (T2 L), ∑ z : T2 L,
          (∑ v : T2 L, if cellPos l v a z = T (cellIdx l v z a).val then (1 : ℝ) else 0) *
          (4 / (l : ℝ) ^ 2 * sqn (HubbardPlane.longHop (f Y) z (z + tor2 (Pi.single a (2 * b + 2 : ℤ))))) := by
        rw [sum_comm]; refine sum_congr rfl fun Y _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun z _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun v _ => by split_ifs <;> simp
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * (4 / (l : ℝ) ^ 2 * ∑ Y : Finset (T2 L), ∑ z : T2 L,
          sqn (HubbardPlane.longHop (f Y) z (z + tor2 (Pi.single a (2 * b + 2 : ℤ))))) := by
        have h1 : ∑ Y : Finset (T2 L), ∑ z : T2 L,
            (∑ v : T2 L, if cellPos l v a z = T (cellIdx l v z a).val then (1 : ℝ) else 0) *
            (4 / (l : ℝ) ^ 2 * sqn (HubbardPlane.longHop (f Y) z (z + tor2 (Pi.single a (2 * b + 2 : ℤ))))) ≤
            ∑ Y : Finset (T2 L), ∑ z : T2 L,
              ((L : ℝ) ^ 2 / (l : ℝ)) *
                (4 / (l : ℝ) ^ 2 * sqn (HubbardPlane.longHop (f Y) z (z + tor2 (Pi.single a (2 * b + 2 : ℤ))))) :=
          sum_le_sum fun Y _ => sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (hcnt z) (mul_nonneg (by positivity) (sqnG_nonneg _))
        exact h1.trans (le_of_eq (by simp only [← mul_sum]))
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * (4 / (l : ℝ) ^ 2 * (D * ((2 * b + 2 : ℕ) : ℝ) ^ 2 * kinG f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhop (by positivity)) (by positivity)
    _ = (L : ℝ) ^ 2 * (4 * D * (2 * (b : ℝ) + 2) ^ 2 / (l : ℝ) ^ 3 * kinG f) := by
        push_cast; field_simp
    _ ≤ (L : ℝ) ^ 2 * ((4 * D * (2 * (b : ℝ) + 2) ^ 2 + 4 * D + 16) / (l : ℝ) ^ 3 * kinG f) := by
        have : 0 ≤ (L : ℝ) ^ 2 * (1 / (l : ℝ) ^ 3 * kinG f) := by positivity
        have h1 : 4 * D * (2 * (b : ℝ) + 2) ^ 2 ≤ 4 * D * (2 * (b : ℝ) + 2) ^ 2 + 4 * D + 16 := by linarith
        gcongr

end NoiseAndPos

end SquareTJ.Large31
