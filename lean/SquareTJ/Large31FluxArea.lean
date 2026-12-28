-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31FluxLines
public import SquareTJ.Large31JumpMean
public import SquareTJ.Large31JumpWeight
public import SquareTJ.Large31JumpSite
public import SquareTJ.Large31FlipGap
public import SquareTJ.Large31Gaps
public import WeakExchange.FlexBonds
import all WeakExchange.FlexBonds
import all SquareTJ.Large31JumpMean
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce
import Mathlib

/-!
# Area-threshold jump error bounds and endpoint fill bounds (`SquareTJ.Large31FluxArea`)

Provides the area-threshold (`|B_I| ≤ κ² l²`, `κ ≤ 1/8`) counterparts of:
- `weight_pair_area`, `weight_sum_area` (for `errWeightArea`),
- `meanM_sq_full_sum`, `meanM_sq_pos_sum` (for `‖meanM‖²` in `(T3)` and `(T4)`),
- `mean_sum_area` (for `errMeanArea` with box radius `ρ = ⌈√κ · l⌉₊`),
- `cell_mean_area` (for `(T3)`),
- `endAmplMaj_sum`, `endFlipMaj_sum` (for endpoint fill discrepancies in `(T4)`, `(T5)`, and `endG`).
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open HubbardDoping.Spin HubbardPlane WeakExchange.Flex
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
  card_fullCell near_of_same_cell wall_fraction wall_separated free_bond weak_bond
open MeasureTheory Finset
open scoped BigOperators

/-! ### Area-threshold definitions -/

section Defs

variable [Mesh] {L : ℕ} [NeZero L]

/-- No hole of `Y` lies in cell `I`, and at most `κ² l²` sites of `I` are flipped. -/
def QuietArea (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (I : T2 L) : Prop :=
  (∀ z ∈ Y, cellIdx l v z ≠ I) ∧ ((ω I).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2

omit [NeZero L] in
lemma regCell_imp_quietArea {r l : ℕ} {κ : ℝ} {v : T2 L} {Y : Finset (T2 L)}
    {ω : T2 L → Label (T2 L)} {I : T2 L} (h : RegCell r l v Y ω κ I) :
    QuietArea κ l v Y ω I :=
  ⟨h.1, h.2.1⟩

open Classical in
/-- Area-threshold weight term at site `s`. -/
def weightAtArea (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (s : T2 L) : ℝ :=
  if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
    ∑ y, (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0)
  else 0

/-- Area-threshold total weight error. -/
def errWeightArea (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ s, weightAtArea κ l v Y g ω s

lemma weightAtArea_nonneg (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (s : T2 L) :
    0 ≤ weightAtArea κ l v Y g ω s := by
  classical
  unfold weightAtArea
  split_ifs
  · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact le_rfl

open Classical in
/-- Area-threshold mean-difference term at site `s`. -/
def meanAtArea (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (ω : T2 L → Label (T2 L)) (s : T2 L) : ℝ :=
  if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) ∧
      ¬Flipped l v ω (s - ee a) ∧ cellIdx l v (s - ee a) = cellIdx l v s then
    ∑ y, (if cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s then
      ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) - amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0)
  else 0

/-- Area-threshold total mean error. -/
def errMeanArea (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ s, meanAtArea κ l v Y g a ω s

lemma meanAtArea_nonneg (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L)) (s : T2 L) :
    0 ≤ meanAtArea κ l v Y g a ω s := by
  classical
  unfold meanAtArea
  split_ifs
  · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact le_rfl

open Classical in
/-- Squared `meanM` at a site `s` in a `QuietArea` cell with `s ± e_a` in the same cell. -/
def meanMSqAt (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (s : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) ∧
      cellIdx l v (s + ee a) = cellIdx l v s ∧ cellIdx l v (s - ee a) = cellIdx l v s then
    ‖meanM l v Y g ω a s‖ ^ 2
  else 0

lemma meanMSqAt_nonneg (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (s : T2 L) (ω : T2 L → Label (T2 L)) :
    0 ≤ meanMSqAt κ l v Y g a s ω := by
  classical
  unfold meanMSqAt; split_ifs <;> positivity

end Defs

/-! ### Area-threshold `weight_pair` and `meanM` norm bounds -/

section WeightArea

variable [Mesh] {L : ℕ} [NeZero L]

abbrev restCellA (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (y : T2 L) : Finset (T2 L) :=
  cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)

open Classical in
/-- Area-threshold `weight_pair`: requires only `κ ≤ 1/4` and `5 ≤ l` (so `4 * (κ² l² + 1) ≤ l² - 1`). -/
lemma weight_pair_area (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v : T2 L) (κ : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) (s y : T2 L) :
    Integrable (fun ω => if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
      (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0)
      (allMeasure _ _) ∧
    ∫ ω, (if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
      (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0)
      ∂allMeasure _ _ ≤
      if s ∈ restCellA l v Y y then
        8 / (l : ℝ) ^ 2 * ∑ q ∈ (restCellA l v Y y).erase s, HubbardDoping.Spin.pairE s q (g y) else 0 := by
  have hR : 0 ≤ if s ∈ restCellA l v Y y then
      8 / (l : ℝ) ^ 2 * ∑ q ∈ (restCellA l v Y y).erase s, HubbardDoping.Spin.pairE s q (g y) else 0 := by
    split_ifs
    · exact mul_nonneg (by positivity) (sum_nonneg fun q _ => HubbardPlane.walk_pairE_nonneg s q (g y))
    · exact le_rfl
  by_cases hc : (cellIdx l v y = cellIdx l v s ∧ y ≠ s) ∧ ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s
  swap
  · have h0 : (fun ω => if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
        (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0) =
        fun _ => (0 : ℝ) := by
      funext ω
      by_cases h1 : ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s)
      · rw [ite_eq_left h1]
        exact ite_eq_right fun h2 => hc ⟨h2, h1.2.1⟩
      · exact ite_eq_right h1
    rw [h0, integral_zero]
    exact ⟨integrable_zero _ _ _, hR⟩
  obtain ⟨⟨hys, hne⟩, hY⟩ := hc
  have hsA : s ∈ restCellA l v Y y := by
    refine mem_filter.mpr ⟨mem_univ _, hys.symm, ?_⟩
    rw [mem_insert]
    rintro (h | h)
    · exact hne h.symm
    · exact hY s h rfl
  have hcard : l ^ 2 - 1 ≤ (restCellA l v Y y).card := by
    refine (WeakExchange.Flex.cell_card_bounds l (by omega) (by omega) v y y (insert y Y) fun w hw hwy => ?_).2.2.1
    rcases mem_insert.mp hw with h | h
    · exact h
    · exact absurd (hwy.trans hys) (hY w h)
  have hl3 : 25 ≤ l ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hl 2)
  have hcR : (l : ℝ) ^ 2 - 1 ≤ ((restCellA l v Y y).card : ℝ) := by
    have h : l ^ 2 ≤ (restCellA l v Y y).card + 1 := by omega
    have h' : ((l ^ 2 : ℕ) : ℝ) ≤ (((restCellA l v Y y).card + 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hl3R : (25 : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast hl3
  obtain ⟨f1, f2⟩ := flip_integral (cellIdx l v) (insert y Y) (g y) (hg.2 y) (cellIdx l v y) s hsA
  obtain ⟨h1, h2⟩ := shift_le l v s _ (fun ω => by split_ifs <;> positivity) f1
  have hle : ∀ ω : T2 L → Label (T2 L), (if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
      (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0) ≤
      if ¬Flipped l v ω s then (if s ∈ (addFlip l v ω s (cellIdx l v y)).2 ∧
        4 * (addFlip l v ω s (cellIdx l v y)).2.card ≤ (cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)).card then
        ‖ampl (cellIdx l v) (insert y Y) (addFlip l v ω s) (g y)‖ ^ 2 else 0) else 0 := by
    intro ω
    by_cases hF : Flipped l v ω s
    · simp [hF]
    by_cases hQ : QuietArea κ l v Y ω (cellIdx l v s)
    · rw [ite_eq_left ⟨hF, hQ⟩, ite_eq_left ⟨hys, hne⟩, ite_eq_left hF, ite_eq_left]
      · exact le_rfl
      · have e : (addFlip l v ω s (cellIdx l v y)).2 = insert s (ω (cellIdx l v s)).2 := by
          rw [hys, addFlip, Function.update_self]
        rw [e]
        refine ⟨mem_insert_self _ _, ?_⟩
        have h3 := card_insert_le s (ω (cellIdx l v s)).2
        have h4 := hQ.2
        have h5 : κ ^ 2 ≤ 1 / 16 := by nlinarith
        have h6 : (((ω (cellIdx l v s)).2.card : ℝ)) ≤ 1 / 16 * (l : ℝ) ^ 2 :=
          h4.trans (mul_le_mul_of_nonneg_right h5 (sq_nonneg _))
        have h7 : ((4 * (insert s (ω (cellIdx l v s)).2).card : ℕ) : ℝ) ≤ ((restCellA l v Y y).card : ℝ) := by
          have h8 : (((insert s (ω (cellIdx l v s)).2).card : ℕ) : ℝ) ≤ (ω (cellIdx l v s)).2.card + 1 := by
            exact_mod_cast h3
          push_cast
          nlinarith
        exact_mod_cast h7
    · rw [ite_eq_right fun h => hQ h.2, ite_eq_left hF]
      split_ifs <;> positivity
  have hmeas : Measurable fun ω => if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
      (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0 := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurable_flips fun B => s ∉ B (cellIdx l v s) ∧ (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
        ((B (cellIdx l v s)).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2
    · simp only [hys, hne, ne_eq, not_false_eq_true, and_self, ite_true]
      exact ((measurable_amplAt l v Y g y).comp (measurable_addFlip l v s)).norm.pow_const 2
  have hint := h1.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    exact hle ω)
  refine ⟨hint, ?_⟩
  rw [ite_eq_left hsA]
  refine (integral_mono hint h1 hle).trans (h2.trans (f2.trans ?_))
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun q _ => HubbardPlane.walk_pairE_nonneg s q (g y))
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

omit [Mesh] in
/-- Area-threshold `weight_sum`: `∑_Y ∫ errWeightArea ≤ C * l⁴ * kinG f`. -/
theorem weight_sum_area : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L)
    (κ : ℝ) (f : Fam L), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ Y, Integrable (fun ω => errWeightArea κ l v Y (f Y) ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errWeightArea κ l v Y (f Y) ω ∂allMeasure _ _ ≤ C * (l : ℝ) ^ 4 * kinG f := by
  obtain ⟨C, hC, H⟩ := loop_pair_sumsG loopG
  refine ⟨8 * C + 16, by positivity, ?_⟩
  intro _ L _ l v κ f hl hL hκ hκ1 hf
  have hl0 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hK := kinG_nonneg f
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hfixed : ∀ Y, Integrable (fun ω => errWeightArea κ l v Y (f Y) ω) (allMeasure _ _) ∧
      ∫ ω, errWeightArea κ l v Y (f Y) ω ∂allMeasure _ _ ≤ 8 / (l : ℝ) ^ 2 * ∑ y, nearPairs l Y y (f Y y) := by
    intro Y
    classical
    have each := weight_pair_area l hl hL16 v κ hκ hκ1 Y (f Y) (hf Y)
    have heq : (fun ω => errWeightArea κ l v Y (f Y) ω) = fun ω => ∑ s, ∑ y,
        if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
          (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y (f Y) (addFlip l v ω s) y‖ ^ 2 else 0)
        else 0 := by
      funext ω
      unfold errWeightArea weightAtArea
      refine sum_congr rfl fun s _ => ?_
      by_cases h : ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s)
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, sum_const_zero]
    rw [heq]
    have hi := fun s (_ : s ∈ (univ : Finset (T2 L))) =>
      integrable_finsetSum univ fun y (_ : y ∈ (univ : Finset (T2 L))) => (each s y).1
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    rw [integral_finsetSum _ hi]
    calc _ ≤ ∑ s, ∑ y, (if s ∈ restCellA l v Y y then
          8 / (l : ℝ) ^ 2 * ∑ q ∈ (restCellA l v Y y).erase s, HubbardDoping.Spin.pairE s q (f Y y) else 0) := by
          refine sum_le_sum fun s _ => ?_
          rw [integral_finsetSum _ fun y _ => (each s y).1]
          exact sum_le_sum fun y _ => (each s y).2
      _ = ∑ y, 8 / (l : ℝ) ^ 2 * ∑ s ∈ restCellA l v Y y, ∑ q ∈ (restCellA l v Y y).erase s,
            HubbardDoping.Spin.pairE s q (f Y y) := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_ite_mem, univ_inter, mul_sum]
      _ ≤ ∑ y, 8 / (l : ℝ) ^ 2 * nearPairs l Y y (f Y y) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine sum_le_nearPairs l Y _ y (f Y y) fun q hq => ?_
          have h := (mem_filter.mp hq).2
          exact ⟨h.2, WeakExchange.Flex.near_own_cell l hl hL16 v y q h.1⟩
      _ = _ := (mul_sum _ _ _).symm
  refine ⟨fun Y => (hfixed Y).1, (sum_le_sum fun Y _ => (hfixed Y).2).trans ?_⟩
  rw [← mul_sum]
  have h2 := (H L l (fun _ _ => 1) f hl (by nlinarith) hf).2.2
  have hl3 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  calc _ ≤ 8 / (l : ℝ) ^ 2 * (C * (l : ℝ) ^ (2 * 2) * ((l : ℝ) ^ 2 * kinG f)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 * C * (l : ℝ) ^ 4 * kinG f := by field_simp
    _ ≤ _ := by
        have : 0 ≤ (l : ℝ) ^ 4 * kinG f := by positivity
        nlinarith

/-- Single-site integral bound for `meanMSqAt` in terms of `sitePairs` at `s ± e_a`. -/
lemma integral_meanMSqAt (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v : T2 L) (κ : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) (a : Fin 2) (s : T2 L) :
    Integrable (meanMSqAt κ l v Y g a s) (allMeasure _ _) ∧
    ∫ ω, meanMSqAt κ l v Y g a s ω ∂allMeasure _ _ ≤
      8 / (l : ℝ) ^ 2 * (sitePairs l Y (s + ee a) s (g (s + ee a)) +
        sitePairs l Y (s - ee a) s (g (s - ee a))) := by
  classical
  have hsp1 := sitePairs_nonneg_aux l Y (s + ee a) s (g (s + ee a))
  have hsp2 := sitePairs_nonneg_aux l Y (s - ee a) s (g (s - ee a))
  by_cases hc : cellIdx l v (s + ee a) = cellIdx l v s ∧ cellIdx l v (s - ee a) = cellIdx l v s
  swap
  · have h0 : meanMSqAt κ l v Y g a s = fun _ => 0 := by
      funext ω; unfold meanMSqAt; exact ite_eq_right fun h => hc h.2.2
    rw [h0, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  have hne1 : s + ee a ≠ s := neighbor_ne (by omega) a s (s + ee a) (Or.inl rfl)
  have hne2 : s - ee a ≠ s := neighbor_ne (by omega) a s (s - ee a) (Or.inr rfl)
  obtain ⟨ip, bp⟩ := weight_pair_area l hl hL v κ hκ hκ1 Y g hg s (s + ee a)
  obtain ⟨im, bm⟩ := weight_pair_area l hl hL v κ hκ hκ1 Y g hg s (s - ee a)
  have hdom : ∀ ω, meanMSqAt κ l v Y g a s ω ≤
      (if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
        (if cellIdx l v (s + ee a) = cellIdx l v s ∧ s + ee a ≠ s then
          ‖amplAt l v Y g (addFlip l v ω s) (s + ee a)‖ ^ 2 else 0) else 0) +
      (if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
        (if cellIdx l v (s - ee a) = cellIdx l v s ∧ s - ee a ≠ s then
          ‖amplAt l v Y g (addFlip l v ω s) (s - ee a)‖ ^ 2 else 0) else 0) := by
    intro ω
    unfold meanMSqAt
    by_cases h1 : ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s)
    · rw [ite_eq_left ⟨h1.1, h1.2, hc.1, hc.2⟩, ite_eq_left h1, ite_eq_left h1,
        ite_eq_left ⟨hc.1, hne1⟩, ite_eq_left ⟨hc.2, hne2⟩]
      unfold meanM
      have h2 : ‖(amplAt l v Y g (addFlip l v ω s) (s + ee a) +
          amplAt l v Y g (addFlip l v ω s) (s - ee a)) / 2‖ ≤
          (‖amplAt l v Y g (addFlip l v ω s) (s + ee a)‖ +
           ‖amplAt l v Y g (addFlip l v ω s) (s - ee a)‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖amplAt l v Y g (addFlip l v ω s) (s + ee a)‖ -
        ‖amplAt l v Y g (addFlip l v ω s) (s - ee a)‖)]
    · rw [ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩, ite_eq_right h1, ite_eq_right h1, add_zero]
  have hmeas : Measurable (meanMSqAt κ l v Y g a s) := by
    unfold meanMSqAt
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurable_flips fun B => s ∉ B (cellIdx l v s) ∧
        ((∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
        ((B (cellIdx l v s)).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2) ∧
        cellIdx l v (s + ee a) = cellIdx l v s ∧ cellIdx l v (s - ee a) = cellIdx l v s
    · unfold meanM
      exact ((((measurable_amplAt l v Y g (s + ee a)).comp (measurable_addFlip l v s)).add
        ((measurable_amplAt l v Y g (s - ee a)).comp (measurable_addFlip l v s))).div_const 2).norm.pow_const 2
  have hint : Integrable (meanMSqAt κ l v Y g a s) (allMeasure _ _) :=
    (ip.add im).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (meanMSqAt_nonneg ..)]
      exact hdom ω)
  refine ⟨hint, ?_⟩
  have hsub : ∀ y : T2 L,
      (if s ∈ restCellA l v Y y then
        8 / (l : ℝ) ^ 2 * ∑ q ∈ (restCellA l v Y y).erase s, HubbardDoping.Spin.pairE s q (g y) else 0) ≤
      8 / (l : ℝ) ^ 2 * sitePairs l Y y s (g y) := by
    intro y
    split_ifs with hsA
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsX : s ∉ insert y Y := (mem_filter.mp hsA).2.2
      refine sum_le_sitePairs l Y _ y s (g y) hsX fun q hq => ?_
      obtain ⟨hqs, hqA⟩ := mem_erase.mp hq
      obtain ⟨-, hqc, hqX⟩ := mem_filter.mp hqA
      exact ⟨hqs.symm, hqX, WeakExchange.Flex.near_own_cell l hl hL v y q hqc⟩
    · exact mul_nonneg (by positivity) (sitePairs_nonneg_aux l Y y s (g y))
  calc ∫ ω, meanMSqAt κ l v Y g a s ω ∂allMeasure _ _
      ≤ ∫ ω, ((if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
          (if cellIdx l v (s + ee a) = cellIdx l v s ∧ s + ee a ≠ s then
            ‖amplAt l v Y g (addFlip l v ω s) (s + ee a)‖ ^ 2 else 0) else 0) +
        (if ¬Flipped l v ω s ∧ QuietArea κ l v Y ω (cellIdx l v s) then
          (if cellIdx l v (s - ee a) = cellIdx l v s ∧ s - ee a ≠ s then
            ‖amplAt l v Y g (addFlip l v ω s) (s - ee a)‖ ^ 2 else 0) else 0)) ∂allMeasure _ _ :=
        integral_mono hint (ip.add im) hdom
    _ = _ + _ := integral_add ip im
    _ ≤ 8 / (l : ℝ) ^ 2 * sitePairs l Y (s + ee a) s (g (s + ee a)) +
        8 / (l : ℝ) ^ 2 * sitePairs l Y (s - ee a) s (g (s - ee a)) :=
        add_le_add (bp.trans (hsub _)) (bm.trans (hsub _))
    _ = _ := by ring

omit [Mesh] in
/-- Full-torus sum of `meanMSqAt` for one translation `v`: bounded by `C * l² * kinG f`. -/
theorem meanMSq_full_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L)
    (κ : ℝ) (f : Fam L) (a : Fin 2), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ Y, Integrable (fun ω => ∑ s : T2 L, meanMSqAt κ l v Y (f Y) a s ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, (∑ s : T2 L, meanMSqAt κ l v Y (f Y) a s ω) ∂allMeasure _ _ ≤
      C * (l : ℝ) ^ 2 * kinG f := by
  obtain ⟨D, hD, H⟩ := loop_pair_sumsG loopG
  refine ⟨16 * D + 16, by positivity, ?_⟩
  intro _ L _ l v κ f a hl hL hκ hκ1 hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hK := kinG_nonneg f
  have each := fun Y s => integral_meanMSqAt l hl hL16 v κ hκ hκ1 Y (f Y) (hf Y) a s
  refine ⟨fun Y => integrable_finsetSum _ fun s _ => (each Y s).1, ?_⟩
  obtain ⟨hp1, hp2, -⟩ := H L l (fun _ _ => 1) f hl (by nlinarith) hf
  have h1 : ∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s + ee a) s (f Y (s + ee a)) ≤
      D * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) := by
    have hre : ∀ Y, ∑ s : T2 L, sitePairs l Y (s + ee a) s (f Y (s + ee a)) =
        ∑ x : T2 L, sitePairs l Y x (x - Pi.single a 1) (f Y x) := fun Y =>
      Fintype.sum_equiv (Equiv.addRight (ee a : T2 L)) _ _ fun s => by
        change sitePairs l Y (s + ee a) s (f Y (s + ee a)) =
          sitePairs l Y (s + ee a) ((s + ee a) - ee a) (f Y (s + ee a))
        rw [add_sub_cancel_right]
    simp_rw [hre]
    have hstep : ∀ Y : Finset (T2 L), ∑ x : T2 L, sitePairs l Y x (x - Pi.single a 1) (f Y x) ≤
        ∑ b : Fin 2, ∑ x : T2 L, sitePairs l Y x (x - Pi.single b 1) (f Y x) := fun Y => by
      rw [Fin.sum_univ_two]
      have h0 : 0 ≤ ∑ x : T2 L, sitePairs l Y x (x - Pi.single 0 1) (f Y x) :=
        sum_nonneg fun x _ => sitePairs_nonneg_aux l Y x (x - Pi.single 0 1) (f Y x)
      have h1' : 0 ≤ ∑ x : T2 L, sitePairs l Y x (x - Pi.single 1 1) (f Y x) :=
        sum_nonneg fun x _ => sitePairs_nonneg_aux l Y x (x - Pi.single 1 1) (f Y x)
      fin_cases a
      · exact le_add_of_nonneg_right h1'
      · exact le_add_of_nonneg_left h0
    exact (sum_le_sum fun Y _ => hstep Y).trans hp2
  have h2 : ∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s - ee a) s (f Y (s - ee a)) ≤
      D * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) := by
    have hre : ∀ Y, ∑ s : T2 L, sitePairs l Y (s - ee a) s (f Y (s - ee a)) =
        ∑ x : T2 L, sitePairs l Y x (x + Pi.single a 1) (f Y x) := fun Y =>
      Fintype.sum_equiv (Equiv.subRight (ee a : T2 L)) _ _ fun s => by
        change sitePairs l Y (s - ee a) s (f Y (s - ee a)) =
          sitePairs l Y (s - ee a) ((s - ee a) + ee a) (f Y (s - ee a))
        rw [sub_add_cancel]
    simp_rw [hre]
    have hstep : ∀ Y : Finset (T2 L), ∑ x : T2 L, sitePairs l Y x (x + Pi.single a 1) (f Y x) ≤
        ∑ b : Fin 2, ∑ x : T2 L, sitePairs l Y x (x + Pi.single b 1) (f Y x) := fun Y => by
      rw [Fin.sum_univ_two]
      have h0 : 0 ≤ ∑ x : T2 L, sitePairs l Y x (x + Pi.single 0 1) (f Y x) :=
        sum_nonneg fun x _ => sitePairs_nonneg_aux l Y x (x + Pi.single 0 1) (f Y x)
      have h1' : 0 ≤ ∑ x : T2 L, sitePairs l Y x (x + Pi.single 1 1) (f Y x) :=
        sum_nonneg fun x _ => sitePairs_nonneg_aux l Y x (x + Pi.single 1 1) (f Y x)
      fin_cases a
      · exact le_add_of_nonneg_right h1'
      · exact le_add_of_nonneg_left h0
    exact (sum_le_sum fun Y _ => hstep Y).trans hp1
  have hlpos : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  calc ∑ Y : Finset (T2 L), ∫ ω, (∑ s : T2 L, meanMSqAt κ l v Y (f Y) a s ω) ∂allMeasure _ _
      = ∑ Y : Finset (T2 L), ∑ s : T2 L, ∫ ω, meanMSqAt κ l v Y (f Y) a s ω ∂allMeasure _ _ :=
        sum_congr rfl fun Y _ => integral_finsetSum _ fun s _ => (each Y s).1
    _ ≤ ∑ Y : Finset (T2 L), ∑ s : T2 L,
          8 / (l : ℝ) ^ 2 * (sitePairs l Y (s + ee a) s (f Y (s + ee a)) +
            sitePairs l Y (s - ee a) s (f Y (s - ee a))) :=
        sum_le_sum fun Y _ => sum_le_sum fun s _ => (each Y s).2
    _ = 8 / (l : ℝ) ^ 2 * ((∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s + ee a) s (f Y (s + ee a))) +
          (∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s - ee a) s (f Y (s - ee a)))) := by
        simp only [← mul_sum, sum_add_distrib]
    _ ≤ 8 / (l : ℝ) ^ 2 * (D * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) +
          D * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = 16 * D * (l : ℝ) ^ 2 * kinG f := by field_simp; ring
    _ ≤ (16 * D + 16) * (l : ℝ) ^ 2 * kinG f := by
        have : 0 ≤ (l : ℝ) ^ 2 * kinG f := by positivity
        nlinarith

omit [Mesh] in
/-- Fixed-position sum of `meanMSqAt` over translations `v` and `Y`: bounded by `L² * C * l * kinG f`. -/
theorem meanMSq_pos_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (f : Fam L)
    (a : Fin 2) (T : ℕ → ℕ), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y, Integrable (fun ω => ∑ s : T2 L,
      if cellPos l v a s = T (cellIdx l v s a).val then meanMSqAt κ l v Y (f Y) a s ω else 0) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ s : T2 L,
      if cellPos l v a s = T (cellIdx l v s a).val then meanMSqAt κ l v Y (f Y) a s ω else 0) ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (l : ℝ) * kinG f) := by
  obtain ⟨D, hD, H⟩ := loop_pair_sumsG loopG
  refine ⟨16 * D + 16, by positivity, ?_⟩
  intro _ L _ l κ f a T hl hL hκ hκ1 hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hK := kinG_nonneg f
  have each := fun v Y s => integral_meanMSqAt l hl hL16 v κ hκ hκ1 Y (f Y) (hf Y) a s
  have hi : ∀ v Y s, Integrable (fun ω =>
      if cellPos l v a s = T (cellIdx l v s a).val then meanMSqAt κ l v Y (f Y) a s ω else 0) (allMeasure _ _) := by
    intro v Y s
    by_cases hp : cellPos l v a s = T (cellIdx l v s a).val
    · simp only [ite_eq_left hp]; exact (each v Y s).1
    · simp only [ite_eq_right hp]; exact integrable_zero _ _ _
  refine ⟨fun v Y => integrable_finsetSum _ fun s _ => hi v Y s, ?_⟩
  obtain ⟨hp1, hp2, -⟩ := H L l (fun _ _ => 1) f hl (by nlinarith) hf
  have h1 : ∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s + ee a) s (f Y (s + ee a)) ≤
      D * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) := by
    have hre : ∀ Y, ∑ s : T2 L, sitePairs l Y (s + ee a) s (f Y (s + ee a)) =
        ∑ x : T2 L, sitePairs l Y x (x - Pi.single a 1) (f Y x) := fun Y =>
      Fintype.sum_equiv (Equiv.addRight (ee a : T2 L)) _ _ fun s => by
        change sitePairs l Y (s + ee a) s (f Y (s + ee a)) =
          sitePairs l Y (s + ee a) ((s + ee a) - ee a) (f Y (s + ee a))
        rw [add_sub_cancel_right]
    simp_rw [hre]
    have hstep : ∀ Y : Finset (T2 L), ∑ x : T2 L, sitePairs l Y x (x - Pi.single a 1) (f Y x) ≤
        ∑ b : Fin 2, ∑ x : T2 L, sitePairs l Y x (x - Pi.single b 1) (f Y x) := fun Y => by
      rw [Fin.sum_univ_two]
      have h0 : 0 ≤ ∑ x : T2 L, sitePairs l Y x (x - Pi.single 0 1) (f Y x) :=
        sum_nonneg fun x _ => sitePairs_nonneg_aux l Y x (x - Pi.single 0 1) (f Y x)
      have h1' : 0 ≤ ∑ x : T2 L, sitePairs l Y x (x - Pi.single 1 1) (f Y x) :=
        sum_nonneg fun x _ => sitePairs_nonneg_aux l Y x (x - Pi.single 1 1) (f Y x)
      fin_cases a
      · exact le_add_of_nonneg_right h1'
      · exact le_add_of_nonneg_left h0
    exact (sum_le_sum fun Y _ => hstep Y).trans hp2
  have h2 : ∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s - ee a) s (f Y (s - ee a)) ≤
      D * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) := by
    have hre : ∀ Y, ∑ s : T2 L, sitePairs l Y (s - ee a) s (f Y (s - ee a)) =
        ∑ x : T2 L, sitePairs l Y x (x + Pi.single a 1) (f Y x) := fun Y =>
      Fintype.sum_equiv (Equiv.subRight (ee a : T2 L)) _ _ fun s => by
        change sitePairs l Y (s - ee a) s (f Y (s - ee a)) =
          sitePairs l Y (s - ee a) ((s - ee a) + ee a) (f Y (s - ee a))
        rw [sub_add_cancel]
    simp_rw [hre]
    have hstep : ∀ Y : Finset (T2 L), ∑ x : T2 L, sitePairs l Y x (x + Pi.single a 1) (f Y x) ≤
        ∑ b : Fin 2, ∑ x : T2 L, sitePairs l Y x (x + Pi.single b 1) (f Y x) := fun Y => by
      rw [Fin.sum_univ_two]
      have h0 : 0 ≤ ∑ x : T2 L, sitePairs l Y x (x + Pi.single 0 1) (f Y x) :=
        sum_nonneg fun x _ => sitePairs_nonneg_aux l Y x (x + Pi.single 0 1) (f Y x)
      have h1' : 0 ≤ ∑ x : T2 L, sitePairs l Y x (x + Pi.single 1 1) (f Y x) :=
        sum_nonneg fun x _ => sitePairs_nonneg_aux l Y x (x + Pi.single 1 1) (f Y x)
      fin_cases a
      · exact le_add_of_nonneg_right h1'
      · exact le_add_of_nonneg_left h0
    exact (sum_le_sum fun Y _ => hstep Y).trans hp1
  have hcnt : ∀ s : T2 L,
      ∑ v : T2 L, (if cellPos l v a s = T (cellIdx l v s a).val then (1 : ℝ) else 0) ≤ (L : ℝ) ^ 2 / (l : ℝ) := by
    intro s
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, le_div_iff₀ (by linarith)]
    have hc := count_pos (by omega : 1 ≤ l) (by omega : l ≤ L) a s T
    have hr : ((l * (univ.filter fun v : T2 L => cellPos l v a s = T (cellIdx l v s a).val).card : ℕ) : ℝ) ≤
        ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hr; linarith
  set B : Finset (T2 L) → T2 L → ℝ := fun Y s =>
    8 / (l : ℝ) ^ 2 * (sitePairs l Y (s + ee a) s (f Y (s + ee a)) +
      sitePairs l Y (s - ee a) s (f Y (s - ee a))) with hB
  have hBnn : ∀ Y s, 0 ≤ B Y s := fun Y s =>
    mul_nonneg (by positivity) (add_nonneg (sitePairs_nonneg_aux ..) (sitePairs_nonneg_aux ..))
  calc ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, (∑ s : T2 L,
        if cellPos l v a s = T (cellIdx l v s a).val then meanMSqAt κ l v Y (f Y) a s ω else 0) ∂allMeasure _ _
      ≤ ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ s : T2 L,
          if cellPos l v a s = T (cellIdx l v s a).val then B Y s else 0 := by
        refine sum_le_sum fun v _ => sum_le_sum fun Y _ => ?_
        rw [integral_finsetSum _ fun s _ => hi v Y s]
        refine sum_le_sum fun s _ => ?_
        by_cases hp : cellPos l v a s = T (cellIdx l v s a).val
        · simp only [ite_eq_left hp]; exact (each v Y s).2
        · simp only [ite_eq_right hp, integral_zero, le_rfl]
    _ = ∑ Y : Finset (T2 L), ∑ s : T2 L,
          (∑ v : T2 L, if cellPos l v a s = T (cellIdx l v s a).val then (1 : ℝ) else 0) * B Y s := by
        rw [sum_comm]
        refine sum_congr rfl fun Y _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun v _ => by split_ifs <;> simp
    _ ≤ ∑ Y : Finset (T2 L), ∑ s : T2 L, ((L : ℝ) ^ 2 / (l : ℝ)) * B Y s :=
        sum_le_sum fun Y _ => sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hcnt s) (hBnn Y s)
    _ = ((L : ℝ) ^ 2 / (l : ℝ)) * (8 / (l : ℝ) ^ 2 *
          ((∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s + ee a) s (f Y (s + ee a))) +
           (∑ Y : Finset (T2 L), ∑ s : T2 L, sitePairs l Y (s - ee a) s (f Y (s - ee a))))) := by
        simp only [hB, ← mul_sum, sum_add_distrib]
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * (8 / (l : ℝ) ^ 2 *
          (D * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f) + D * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinG f))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)) (by positivity)
    _ = (L : ℝ) ^ 2 * (16 * D * (l : ℝ) * kinG f) := by field_simp; ring
    _ ≤ (L : ℝ) ^ 2 * ((16 * D + 16) * (l : ℝ) * kinG f) := by
        have : 0 ≤ (L : ℝ) ^ 2 * ((l : ℝ) * kinG f) := by positivity
        nlinarith

end WeightArea

/-! ### Area-threshold `errMeanArea` and `cell_mean_area` -/

section MeanArea

variable [Mesh] {L : ℕ} [NeZero L]

open Classical in
private def mean_phi_area (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (s : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  if (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
      ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
      ¬Flipped l v ω (s - ee a) ∧ cellIdx l v (s - ee a) = cellIdx l v s then
    ∑ y, if cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s then
      ‖amplAt l v Y g ω (s - ee a) - amplAt l v Y g ω y‖ ^ 2
    else 0
  else 0

private lemma mean_phi_area_nonneg (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (s : T2 L) (ω : T2 L → Label (T2 L)) :
    0 ≤ mean_phi_area κ l v Y g a s ω := by
  classical
  unfold mean_phi_area
  split_ifs
  · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact le_rfl

private lemma mean_measurable_phi_area (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (s : T2 L) :
    Measurable (mean_phi_area κ l v Y g a s) := by
  classical
  have hc : MeasurableSet {ω : T2 L → Label (T2 L) |
      (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
      ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
      ¬Flipped l v ω (s - ee a) ∧ cellIdx l v (s - ee a) = cellIdx l v s} :=
    measurable_flips fun B =>
      (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
      ((B (cellIdx l v s)).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
      (s - ee a) ∉ B (cellIdx l v (s - ee a)) ∧ cellIdx l v (s - ee a) = cellIdx l v s
  have hsum : Measurable (fun ω : T2 L → Label (T2 L) =>
      ∑ y, if cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s then
        ‖amplAt l v Y g ω (s - ee a) - amplAt l v Y g ω y‖ ^ 2 else 0) :=
    Finset.measurable_sum _ fun y _ => Measurable.ite
      (measurable_flips fun B => cellIdx l v y = cellIdx l v s ∧ y ∉ B (cellIdx l v y) ∧ y ≠ s)
      (((measurable_amplAt l v Y g (s - ee a)).sub (measurable_amplAt l v Y g y)).norm.pow_const 2)
      measurable_const
  exact Measurable.ite hc hsum measurable_const

private def mean_good_area (κ : ℝ) (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (s : T2 L) : Prop :=
  Flipped l v ω s ∧ ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1

open Classical in
private lemma mean_one_site_area (κ : ℝ) (l ρ : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (hL : 2 * l ≤ L) (hκl : 1 ≤ 3 * κ ^ 2 * (l : ℝ) ^ 2)
    (hρ : 1 ≤ ρ) (hρl : ρ ≤ l) (hsmall : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2)
    (ω : T2 L → Label (T2 L)) (s : T2 L) :
    (if Flipped l v ω s then mean_phi_area κ l v Y g a s ω else 0) ≤
      32 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2 * mean_row ρ l v Y g ω (s - ee a) +
        4 / (ρ : ℝ) ^ 2 * ∑ w, if mean_good_area κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0 := by
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
  have hrhs : 0 ≤ 32 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2 * mean_row ρ l v Y g ω (s - ee a) +
      4 / (ρ : ℝ) ^ 2 * ∑ w, if mean_good_area κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
        mean_row (2 * l) l v Y g ω w else 0 := by
    have h1 := mean_row_nonneg ρ l v Y g ω (s - ee a)
    have h2 : 0 ≤ ∑ w, if mean_good_area κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
        mean_row (2 * l) l v Y g ω w else 0 :=
      sum_nonneg fun w _ => by split_ifs; exact mean_row_nonneg ..; exact le_rfl
    positivity
  by_cases hs : Flipped l v ω s
  swap
  · rw [ite_eq_right hs]; exact hrhs
  rw [ite_eq_left hs]
  unfold mean_phi_area
  by_cases hc : (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
      ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
      ¬Flipped l v ω (s - ee a) ∧ cellIdx l v (s - ee a) = cellIdx l v s
  swap
  · rw [ite_eq_right hc]; exact hrhs
  rw [ite_eq_left hc]
  obtain ⟨-, hB, hz, hcell⟩ := hc
  have hgood : mean_good_area κ l v ω s := ⟨hs, hB⟩
  obtain ⟨N, hN, hN'⟩ := mean_near_cell l ρ (by omega) hρ hρl v (s - ee a)
  let Q : Finset (T2 L) := N \ (ω (cellIdx l v s)).2
  let S : Finset (T2 L) := univ.filter fun y => cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s
  have hQ : ∀ w ∈ Q, cellIdx l v (s - ee a) = cellIdx l v w ∧ Near ρ (s - ee a) w ∧ ¬Flipped l v ω w := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hw
    refine ⟨(hN' w h1).1, (hN' w h1).2, ?_⟩
    unfold Flipped; rw [← (hN' w h1).1, hcell]; exact h2
  have hQc : (ρ : ℝ) ^ 2 / 2 ≤ Q.card := by
    have h1 : N.card - (ω (cellIdx l v s)).2.card ≤ Q.card := le_card_sdiff _ _
    have h2 : (N.card : ℝ) ≤ Q.card + (ω (cellIdx l v s)).2.card := by
      have : N.card ≤ Q.card + (ω (cellIdx l v s)).2.card := by omega
      exact_mod_cast this
    have h3 : (ρ : ℝ) ^ 2 ≤ N.card := by exact_mod_cast hN
    linarith
  have hSc : (S.card : ℝ) ≤ 8 * (l : ℝ) ^ 2 := by
    have h1 : S ⊆ fullCell l v (cellIdx l v s) := fun y hy =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.1⟩
    have h2 := (card_le_card h1).trans (card_fullCell l (by omega) (by omega) v s).2
    have h3 : (S.card : ℝ) ≤ (2 * (l : ℝ)) ^ 2 := by exact_mod_cast h2
    nlinarith [sq_nonneg (l : ℝ)]
  have h := mean_average S Q (fun y => amplAt l v Y g ω y) (amplAt l v Y g ω (s - ee a))
    ((ρ : ℝ) ^ 2 / 2) (8 * (l : ℝ) ^ 2) (by positivity) hQc hSc
  have e1 : ∑ w ∈ Q, ‖amplAt l v Y g ω w - amplAt l v Y g ω (s - ee a)‖ ^ 2 ≤
      mean_row ρ l v Y g ω (s - ee a) := by
    unfold mean_row
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => sq_nonneg _
    exact mem_filter.mpr ⟨mem_univ _, (hQ w hw).1, (hQ w hw).2.1, hz, (hQ w hw).2.2⟩
  have e2 : ∑ w ∈ Q, ∑ y ∈ S, ‖amplAt l v Y g ω y - amplAt l v Y g ω w‖ ^ 2 ≤
      ∑ w, if mean_good_area κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
        mean_row (2 * l) l v Y g ω w else 0 := by
    rw [← sum_filter]
    refine le_trans (sum_le_sum fun w hw => ?_)
      (sum_le_sum_of_subset_of_nonneg (s := Q) (fun w hw => ?_) fun _ _ _ => mean_row_nonneg ..)
    · unfold mean_row
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
      obtain ⟨h1, h2, -⟩ := (mem_filter.mp hy).2
      have h4 : cellIdx l v w = cellIdx l v y := (hQ w hw).1.symm.trans (hcell.trans h1.symm)
      exact mem_filter.mpr ⟨mem_univ _, h4, near_of_same_cell l (by omega) (by omega) v w y h4,
        (hQ w hw).2.2, h2⟩
    · exact mem_filter.mpr ⟨mem_univ _, hgood, (hQ w hw).1.symm.trans hcell⟩
  rw [← sum_filter]
  refine h.trans ?_
  have f1 : 2 * (8 * (l : ℝ) ^ 2) / ((ρ : ℝ) ^ 2 / 2) = 32 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2 := by ring
  have f2 : 2 / ((ρ : ℝ) ^ 2 / 2) = 4 / (ρ : ℝ) ^ 2 := by ring
  rw [f1, f2]
  gcongr

open Classical in
private lemma mean_shift_bound_area (κ : ℝ) (l ρ : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (hL : 2 * l ≤ L)
    (hκl : 1 ≤ 3 * κ ^ 2 * (l : ℝ) ^ 2) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l)
    (hsmall : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2) (ω : T2 L → Label (T2 L)) :
    (∑ s, if Flipped l v ω s then mean_phi_area κ l v Y g a s ω else 0) ≤
      32 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2 * errPair ρ l v Y g ω +
        16 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2 * errPair (2 * l) l v Y g ω := by
  have hE : ∀ r, errPair r l v Y g ω = ∑ x, mean_row r l v Y g ω x := fun _ => rfl
  have hcount : ∀ w, ((univ.filter fun s : T2 L => mean_good_area κ l v ω s ∧
      cellIdx l v w = cellIdx l v s).card : ℝ) ≤ 4 * κ ^ 2 * (l : ℝ) ^ 2 := by
    intro w
    rcases (univ.filter fun s : T2 L => mean_good_area κ l v ω s ∧
        cellIdx l v w = cellIdx l v s).eq_empty_or_nonempty with h | ⟨s, hs⟩
    · rw [h, card_empty, Nat.cast_zero]; positivity
    · obtain ⟨⟨-, hB⟩, hsc⟩ := (mem_filter.mp hs).2
      have hsub : (univ.filter fun s : T2 L => mean_good_area κ l v ω s ∧
          cellIdx l v w = cellIdx l v s) ⊆ (ω (cellIdx l v w)).2 := by
        intro t ht
        obtain ⟨⟨h1, -⟩, h2⟩ := (mem_filter.mp ht).2
        rw [h2]; exact h1
      have h1 : ((univ.filter fun s : T2 L => mean_good_area κ l v ω s ∧
          cellIdx l v w = cellIdx l v s).card : ℝ) ≤ (ω (cellIdx l v w)).2.card := by
        exact_mod_cast card_le_card hsub
      rw [hsc] at h1 ⊢
      linarith
  have hfar : ∑ s, (∑ w, if mean_good_area κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
      mean_row (2 * l) l v Y g ω w else 0) ≤ 4 * κ ^ 2 * (l : ℝ) ^ 2 * errPair (2 * l) l v Y g ω := by
    rw [sum_comm, hE, mul_sum]
    refine sum_le_sum fun w _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcount w) (mean_row_nonneg ..)
  have hnear : ∑ s, mean_row ρ l v Y g ω (s - ee a) = errPair ρ l v Y g ω :=
    Equiv.sum_comp (Equiv.subRight (ee a : T2 L)) fun x => mean_row ρ l v Y g ω x
  calc _ ≤ ∑ s, (32 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2 * mean_row ρ l v Y g ω (s - ee a) +
        4 / (ρ : ℝ) ^ 2 * ∑ w, if mean_good_area κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0) :=
        sum_le_sum fun s _ => mean_one_site_area κ l ρ v Y g a hL hκl hρ hρl hsmall ω s
    _ = 32 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2 * errPair ρ l v Y g ω +
        4 / (ρ : ℝ) ^ 2 * ∑ s, (∑ w, if mean_good_area κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hnear]
    _ ≤ 32 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2 * errPair ρ l v Y g ω +
        4 / (ρ : ℝ) ^ 2 * (4 * κ ^ 2 * (l : ℝ) ^ 2 * errPair (2 * l) l v Y g ω) := by gcongr
    _ = _ := by ring

open Classical in
private lemma mean_errMeanArea_eq (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (hL : 2 ≤ L) (ω : T2 L → Label (T2 L)) :
    errMeanArea κ l v Y g a ω =
      ∑ s, if ¬Flipped l v ω s then mean_phi_area κ l v Y g a s (addFlip l v ω s) else 0 := by
  unfold errMeanArea meanAtArea
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Flipped l v ω s
  · simp [hs]
  · have hsB : s ∉ (ω (cellIdx l v s)).2 := hs
    have hzs : s - ee a ≠ s := mean_predecessor_ne hL a s
    have hcard : (((addFlip l v ω s) (cellIdx l v s)).2.card : ℝ) =
        ((ω (cellIdx l v s)).2.card : ℝ) + 1 := by
      simp [addFlip, card_insert_of_notMem hsB]
    have hcond : ((∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
        (((addFlip l v ω s) (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
        ¬Flipped l v (addFlip l v ω s) (s - ee a) ∧ cellIdx l v (s - ee a) = cellIdx l v s) ↔
        (QuietArea κ l v Y ω (cellIdx l v s) ∧ ¬Flipped l v ω (s - ee a) ∧
          cellIdx l v (s - ee a) = cellIdx l v s) := by
      rw [hcard, mean_addFlip_flipped l v ω s (s - ee a) hzs]
      unfold QuietArea
      constructor
      · rintro ⟨hY, hB, hz, hc⟩; exact ⟨⟨hY, by linarith⟩, hz, hc⟩
      · rintro ⟨⟨hY, hB⟩, hz, hc⟩; exact ⟨hY, by linarith, hz, hc⟩
    have hinner : (∑ y : T2 L, if cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s then
          ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) - amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) =
        ∑ y : T2 L, if cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v (addFlip l v ω s) y ∧ y ≠ s then
          ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) - amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0 := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hys : y = s
      · subst y; simp
      · simp only [mean_addFlip_flipped l v ω s y hys]
    simp only [hs, not_false_eq_true, true_and, ite_true]
    unfold mean_phi_area
    rw [hinner]
    exact if_congr hcond.symm rfl rfl

omit [Mesh] in
/-- Area-threshold `mean_sum`: with `ρ = ⌈√κ · l⌉₊`, gives `C * κ * l⁴ * kinG f`. -/
theorem mean_sum_area : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L)
    (κ : ℝ) (f : Fam L) (a : Fin 2), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 8 →
    1 ≤ 3 * κ ^ 2 * (l : ℝ) ^ 2 → 1 ≤ κ * (l : ℝ) ^ 2 → (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ Y, Integrable (fun ω => errMeanArea κ l v Y (f Y) a ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errMeanArea κ l v Y (f Y) a ω ∂allMeasure _ _ ≤
      C * κ * (l : ℝ) ^ 4 * kinG f := by
  obtain ⟨D, hD, hpair⟩ := pair_sum loopG
  refine ⟨512 * (D + 1), by positivity, ?_⟩
  intro _ L _ l v κ f a hl hCL hκ hκ8 hκl2 hκl1 hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hL : 2 * l ≤ L := by
    have : (2 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hK := kinG_nonneg f
  set ρ : ℕ := ⌈Real.sqrt κ * (l : ℝ)⌉₊ with hρdef
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt κ * (l : ℝ) := by
    have h1 : (1 : ℝ) ^ 2 ≤ (Real.sqrt κ * (l : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκ.le]; linarith
    have hnn : 0 ≤ Real.sqrt κ * (l : ℝ) := mul_nonneg (Real.sqrt_nonneg κ) (Nat.cast_nonneg l)
    nlinarith
  have hρ_ge : Real.sqrt κ * (l : ℝ) ≤ (ρ : ℝ) := Nat.le_ceil _
  have hρ_lt : (ρ : ℝ) < Real.sqrt κ * (l : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hρ_le2 : (ρ : ℝ) ≤ 2 * Real.sqrt κ * (l : ℝ) := by linarith
  have hρ1 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ ρ := hsq_ge1.trans hρ_ge
    exact_mod_cast this
  have hρl : ρ ≤ l := by
    have hsq8 : Real.sqrt κ ≤ 1 / 2 := by
      have : Real.sqrt κ ^ 2 ≤ (1 / 2) ^ 2 := by rw [Real.sq_sqrt hκ.le]; linarith
      nlinarith [Real.sqrt_nonneg κ]
    have hle : (ρ : ℝ) ≤ (l : ℝ) := by nlinarith
    exact_mod_cast hle
  have hρsq_ge : κ * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by
    have : (Real.sqrt κ * (l : ℝ)) ^ 2 ≤ (ρ : ℝ) ^ 2 := by gcongr
    rwa [mul_pow, Real.sq_sqrt hκ.le] at this
  have hρsq_le : (ρ : ℝ) ^ 2 ≤ 4 * κ * (l : ℝ) ^ 2 := by
    have : (ρ : ℝ) ^ 2 ≤ (2 * Real.sqrt κ * (l : ℝ)) ^ 2 := by gcongr
    have e : (2 * Real.sqrt κ * (l : ℝ)) ^ 2 = 4 * κ * (l : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hκ.le]; ring
    linarith
  have hsmall : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by
    have : 8 * κ ^ 2 ≤ κ := by nlinarith
    have : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ κ * (l : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith
  have hρL : D * (ρ : ℝ) ≤ (L : ℝ) := by
    have : (ρ : ℝ) ≤ l := by exact_mod_cast hρl
    nlinarith
  have h2lL : D * ((2 * l : ℕ) : ℝ) ≤ (L : ℝ) := by push_cast; nlinarith
  have hpρ := hpair L l ρ v (fun _ _ => 1) f hρ1 hρL hf
  have hp2l := hpair L l (2 * l) v (fun _ _ => 1) f (by omega) h2lL hf
  let A : ℝ := 32 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2
  let B : ℝ := 16 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 2
  have hlocal : ∀ Y, Integrable (fun ω => errMeanArea κ l v Y (f Y) a ω) (allMeasure _ _) ∧
      ∫ ω, errMeanArea κ l v Y (f Y) a ω ∂allMeasure _ _ ≤
        A * ∫ ω, errPair ρ l v Y (f Y) ω ∂allMeasure _ _ +
        B * ∫ ω, errPair (2 * l) l v Y (f Y) ω ∂allMeasure _ _ := by
    intro Y
    classical
    let F : (T2 L → Label (T2 L)) → ℝ :=
      fun ω => A * errPair ρ l v Y (f Y) ω + B * errPair (2 * l) l v Y (f Y) ω
    have hFi : Integrable F (allMeasure _ _) := ((hpρ.1 Y).const_mul A).add ((hp2l.1 Y).const_mul B)
    have hdom := mean_shift_bound_area κ l ρ v Y (f Y) a hL hκl2 hρ1 hρl hsmall
    have hnn : ∀ s ω, 0 ≤ if Flipped l v ω s then mean_phi_area κ l v Y (f Y) a s ω else 0 := fun s ω => by
      split_ifs; exact mean_phi_area_nonneg ..; exact le_rfl
    have hterm : ∀ s, Integrable (fun ω => if Flipped l v ω s then mean_phi_area κ l v Y (f Y) a s ω else 0)
        (allMeasure _ _) := fun s =>
      hFi.mono' (Measurable.ite (measurable_flips fun C => s ∈ C (cellIdx l v s))
        (mean_measurable_phi_area κ l v Y (f Y) a s) measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (hnn s ω)]
          exact (single_le_sum (fun t _ => hnn t ω) (mem_univ s)).trans (hdom ω))
    have hshift := fun s => label_shift l v s (mean_phi_area κ l v Y (f Y) a s)
      (mean_phi_area_nonneg κ l v Y (f Y) a s) (hterm s)
    have heq : (fun ω => errMeanArea κ l v Y (f Y) a ω) = fun ω => ∑ s : T2 L,
        if ¬Flipped l v ω s then mean_phi_area κ l v Y (f Y) a s (addFlip l v ω s) else 0 :=
      funext (mean_errMeanArea_eq κ l v Y (f Y) a (by omega))
    have hi_src := integrable_finsetSum univ fun s _ => (hshift s).1
    have hi_rhs := integrable_finsetSum univ fun s _ => hterm s
    refine ⟨heq ▸ hi_src, ?_⟩
    calc ∫ ω, errMeanArea κ l v Y (f Y) a ω ∂allMeasure _ _
        = ∑ s : T2 L, ∫ ω, (if ¬Flipped l v ω s then
            mean_phi_area κ l v Y (f Y) a s (addFlip l v ω s) else 0) ∂allMeasure _ _ := by
          rw [heq]; exact integral_finsetSum _ fun s _ => (hshift s).1
      _ = ∑ s : T2 L, ∫ ω, (if Flipped l v ω s then mean_phi_area κ l v Y (f Y) a s ω else 0) ∂allMeasure _ _ :=
          sum_congr rfl fun s _ => (hshift s).2
      _ = ∫ ω, (∑ s : T2 L, if Flipped l v ω s then mean_phi_area κ l v Y (f Y) a s ω else 0) ∂allMeasure _ _ :=
          (integral_finsetSum _ fun s _ => hterm s).symm
      _ ≤ ∫ ω, F ω ∂allMeasure _ _ := integral_mono hi_rhs hFi hdom
      _ = _ := by
          dsimp [F]
          rw [integral_add ((hpρ.1 Y).const_mul A) ((hp2l.1 Y).const_mul B),
            integral_const_mul, integral_const_mul]
  refine ⟨fun Y => (hlocal Y).1, ?_⟩
  have hρpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ1
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  calc ∑ Y : Finset (T2 L), ∫ ω, errMeanArea κ l v Y (f Y) a ω ∂allMeasure _ _
      ≤ ∑ Y : Finset (T2 L), (A * ∫ ω, errPair ρ l v Y (f Y) ω ∂allMeasure _ _ +
          B * ∫ ω, errPair (2 * l) l v Y (f Y) ω ∂allMeasure _ _) :=
        sum_le_sum fun Y _ => (hlocal Y).2
    _ = A * (∑ Y, ∫ ω, errPair ρ l v Y (f Y) ω ∂allMeasure _ _) +
        B * (∑ Y, ∫ ω, errPair (2 * l) l v Y (f Y) ω ∂allMeasure _ _) := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ A * (D * (ρ : ℝ) ^ 4 * kinG f) + B * (D * ((2 * l : ℕ) : ℝ) ^ 4 * kinG f) :=
        add_le_add (mul_le_mul_of_nonneg_left hpρ.2 hA0) (mul_le_mul_of_nonneg_left hp2l.2 hB0)
    _ ≤ 512 * (D + 1) * κ * (l : ℝ) ^ 4 * kinG f := by
        have t1 : A * (D * (ρ : ℝ) ^ 4 * kinG f) = 32 * D * (ρ : ℝ) ^ 2 * (l : ℝ) ^ 2 * kinG f := by
          dsimp [A]; field_simp
        have t1' : 32 * D * (ρ : ℝ) ^ 2 * (l : ℝ) ^ 2 * kinG f ≤
            128 * D * κ * (l : ℝ) ^ 4 * kinG f := by
          have : 32 * D * (ρ : ℝ) ^ 2 ≤ 32 * D * (4 * κ * (l : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hρsq_le (by positivity)
          have := mul_le_mul_of_nonneg_right this (show 0 ≤ (l : ℝ) ^ 2 * kinG f by positivity)
          linarith
        have t2 : B * (D * ((2 * l : ℕ) : ℝ) ^ 4 * kinG f) =
            256 * D * (κ ^ 2 * (l : ℝ) ^ 6 / (ρ : ℝ) ^ 2) * kinG f := by
          dsimp [B]; push_cast; field_simp; ring
        have t2_frac : κ ^ 2 * (l : ℝ) ^ 6 / (ρ : ℝ) ^ 2 ≤ κ * (l : ℝ) ^ 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hρpos)]
          have : κ * (l : ℝ) ^ 4 * (κ * (l : ℝ) ^ 2) ≤ κ * (l : ℝ) ^ 4 * (ρ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hρsq_ge (by positivity)
          linarith
        have t2' : 256 * D * (κ ^ 2 * (l : ℝ) ^ 6 / (ρ : ℝ) ^ 2) * kinG f ≤
            256 * D * κ * (l : ℝ) ^ 4 * kinG f := by
          have := mul_le_mul_of_nonneg_left t2_frac (show 0 ≤ 256 * D by positivity)
          have := mul_le_mul_of_nonneg_right this hK
          linarith
        have hpos : 0 ≤ κ * (l : ℝ) ^ 4 * kinG f := by positivity
        nlinarith

open Classical in
/-- Area-threshold `cell_mean`: identical to `Large31JumpSite.cell_mean` with `QuietArea`. -/
lemma cell_mean_area (κ : ℝ) (l : ℕ) (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2)
    (ω : T2 L → Label (T2 L)) (J x₀ : T2 L) (hx₀ : cellIdx l v x₀ = J)
    (hQ : QuietArea κ l v Y ω J) (T : Finset (T2 L))
    (hT : ∀ s ∈ T, cellIdx l v s = J ∧ ¬Flipped l v ω s ∧
      cellIdx l v (s + ee a) = J ∧ cellIdx l v (s - ee a) = J ∧
      ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a))
    (ε : ℝ) (hε : ε ≤ 1 / 4) (hc : (1 - ε) * (fullCell l v J).card ≤ T.card) :
    ‖(∑ s ∈ T, meanM l v Y g ω a s) / (T.card : ℂ)‖ ^ 2 ≤
      64 / ((fullCell l v J).card : ℝ) ^ 2 * ∑ s ∈ fullCell l v J, meanAtArea κ l v Y g a ω s +
      64 / ((fullCell l v J).card : ℝ) ^ 3 * ∑ s ∈ fullCell l v J, selfAt l v Y g a ω s +
      64 * ε / ((fullCell l v J).card : ℝ) ^ 2 * ∑ s ∈ fullCell l v J, weightAtArea κ l v Y g ω s +
      1 / (T.card : ℝ) * ∑ s ∈ fullCell l v J, dipAt l v Y g a ω s := by
  subst hx₀
  set J := cellIdx l v x₀ with hJ
  set n := (fullCell l v J).card with hn
  have hn3 : l ^ 2 ≤ n := (card_fullCell l (by omega) hL v x₀).1
  have hl3 : 25 ≤ l ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hl 2)
  have hn1 : 1 ≤ n := by omega
  set U := (fullCell l v J).filter fun s => ¬Flipped l v ω s with hU
  have hmemD : ∀ s, s ∈ fullCell l v J ↔ cellIdx l v s = J := fun s => by simp [fullCell]
  have hmemU : ∀ s, s ∈ U ↔ cellIdx l v s = J ∧ ¬Flipped l v ω s := fun s => by simp [hU, hmemD]
  have hTU : T ⊆ U := fun s hs => (hmemU s).2 ⟨(hT s hs).1, (hT s hs).2.1⟩
  have hTD : T ⊆ fullCell l v J := fun s hs => (hmemD s).2 (hT s hs).1
  have hB : 2 * (ω J).2.card + 2 ≤ n := by
    have h1 := hQ.2
    have h2 : κ ^ 2 ≤ 1 / 16 := by nlinarith
    have h3 : ((ω J).2.card : ℝ) ≤ (l : ℝ) ^ 2 / 16 := by nlinarith [sq_nonneg (l : ℝ)]
    have h4 : (l : ℝ) ^ 2 ≤ n := by exact_mod_cast hn3
    have hl2r : (25 : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast hl3
    have h5 : (2 * (ω J).2.card + 2 : ℝ) ≤ n := by nlinarith
    exact_mod_cast h5
  have h0 : ∀ y ∈ U, ∑ s ∈ U, amplAt l v Y g (addFlip l v ω s) y = 0 := by
    intro y hy
    have hyJ := ((hmemU y).1 hy).1
    have hz := zero_mean l v Y g ω y (by rw [hyJ]; exact hQ.1) (by rw [hyJ]; exact hB)
    rw [hyJ, ← sum_filter] at hz
    refine (sum_congr ?_ fun _ _ => rfl).trans hz
    ext s; simp [hmemU]
  have hd : ∀ s ∈ U, amplAt l v Y g (addFlip l v ω s) s = 0 := fun s _ =>
    amplAt_flipped l v Y g _ s (flipped_addFlip_self l v ω s)
  have hmain := HubbardTexture.mean_abs U T hTU n (card_filter_le _ _) hn1 ε hε hc
    (fun s y => amplAt l v Y g (addFlip l v ω s) y) (fun s => amplAt l v Y g (addFlip l v ω s) (s - ee a)) h0 hd
  have hε0 : 0 ≤ ε := by
    have h1 : (T.card : ℝ) ≤ n := by exact_mod_cast card_le_card hTD
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have s1 : ∑ s ∈ T, ∑ y ∈ U.erase s,
      ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) - amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 ≤
      ∑ s ∈ fullCell l v J, meanAtArea κ l v Y g a ω s := by
    refine (sum_le_sum fun s hs => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hTD fun s _ _ => meanAtArea_nonneg ..)
    obtain ⟨p1, p2, _, p4, _, p6⟩ := hT s hs
    unfold meanAtArea
    rw [p1, ite_eq_left ⟨p2, hQ, p6, p4⟩, ← sum_filter]
    refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
    ext y; simp only [mem_erase, hmemU, mem_filter, mem_univ, true_and]; tauto
  have s2 : ∑ s ∈ T, ‖amplAt l v Y g (addFlip l v ω s) (s - ee a)‖ ^ 2 ≤
      ∑ s ∈ fullCell l v J, selfAt l v Y g a ω s := by
    refine (sum_le_sum fun s hs => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hTD fun s _ _ => selfAt_nonneg s)
    unfold selfAt; rw [ite_eq_left (hT s hs).2.1]
  have s3 : ∑ s ∈ U, ∑ y ∈ U.erase s, ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 ≤
      ∑ s ∈ fullCell l v J, weightAtArea κ l v Y g ω s := by
    refine (sum_le_sum fun s hs => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => weightAtArea_nonneg ..)
    obtain ⟨p1, p2⟩ := (hmemU s).1 hs
    unfold weightAtArea
    rw [p1, ite_eq_left ⟨p2, hQ⟩, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
    rw [mem_erase, hmemU] at hy
    exact mem_filter.mpr ⟨mem_univ _, hy.2.1, hy.1⟩
  have s4 : ∑ s ∈ T, ‖dipM l v Y g ω a s / 2‖ ^ 2 ≤ 1 / 4 * ∑ s ∈ fullCell l v J, dipAt l v Y g a ω s := by
    rw [mul_sum]
    refine (sum_le_sum fun s hs => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hTD fun s _ _ => mul_nonneg (by norm_num) (dipAt_nonneg s))
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hT s hs
    unfold dipAt
    rw [p1, ite_eq_left ⟨p2, p3, p4, p5, p6⟩, norm_div, div_pow]
    norm_num; ring_nf; exact le_rfl
  have hsplit : (∑ s ∈ T, meanM l v Y g ω a s) / (T.card : ℂ) =
      (∑ s ∈ T, amplAt l v Y g (addFlip l v ω s) (s - ee a)) / (T.card : ℂ) +
      (∑ s ∈ T, dipM l v Y g ω a s / 2) / (T.card : ℂ) := by
    rw [← add_div, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun s _ => by simp only [meanM, dipM]; ring
  have htwo : ∀ p q : ℂ, ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := fun p q => by
    have h1 := norm_add_le p q
    have h2 : ‖p + q‖ ^ 2 ≤ (‖p‖ + ‖q‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
  have havg : ‖(∑ s ∈ T, dipM l v Y g ω a s / 2) / (T.card : ℂ)‖ ^ 2 ≤
      1 / (T.card : ℝ) * ∑ s ∈ T, ‖dipM l v Y g ω a s / 2‖ ^ 2 := by
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    have hTc : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hTne
    have hcs : ‖∑ s ∈ T, dipM l v Y g ω a s / 2‖ ^ 2 ≤ (T.card : ℝ) * ∑ s ∈ T, ‖dipM l v Y g ω a s / 2‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    rw [norm_div, div_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
    exact hcs.trans (le_of_eq (by field_simp))
  have hdip := havg.trans (mul_le_mul_of_nonneg_left s4 (by positivity))
  have m1 := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ 32 / (n : ℝ) ^ 2 by positivity)
  have m2 := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ 32 / (n : ℝ) ^ 3 by positivity)
  have m3 := mul_le_mul_of_nonneg_left s3 (show (0 : ℝ) ≤ 32 * ε / (n : ℝ) ^ 2 by positivity)
  have hdn : 0 ≤ 1 / (T.card : ℝ) * ∑ s ∈ fullCell l v J, dipAt l v Y g a ω s :=
    mul_nonneg (by positivity) (sum_nonneg fun s _ => dipAt_nonneg s)
  rw [hsplit]
  refine (htwo _ _).trans ?_
  have e1 : 64 / (n : ℝ) ^ 2 = 2 * (32 / (n : ℝ) ^ 2) := by ring
  have e2 : 64 / (n : ℝ) ^ 3 = 2 * (32 / (n : ℝ) ^ 3) := by ring
  have e3 : 64 * ε / (n : ℝ) ^ 2 = 2 * (32 * ε / (n : ℝ) ^ 2) := by ring
  rw [e1, e2, e3]
  linarith [hmain, hdip, m1, m2, m3, hdn]

end MeanArea

/-! ### Endpoint fill discrepancy majorants (free `amplAt` and flipped `meanM`) -/

section EndpointFill

variable [Mesh] {L : ℕ} [NeZero L]

omit [Mesh] in
/-- Geometric sum bound: `∑_{k ∈ [1, K], 2^k ≤ M} (2^k)² ≤ 2 * M²`. -/
lemma sum_sq_two_pow_le (K : ℕ) (M : ℝ) (_hM : 0 ≤ M) :
    ∑ k ∈ (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ M), ((2 : ℝ) ^ k) ^ 2 ≤ 2 * M ^ 2 := by
  set S := (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ M) with hS
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE, sum_empty]; positivity
  set m := S.max' hne with hm
  have hm_mem : m ∈ S := max'_mem S hne
  have h2m_le : (2 : ℝ) ^ m ≤ M := by
    have := (mem_filter.mp hm_mem).2
    exact_mod_cast this
  have hsub : S ⊆ range (m + 1) := fun k hk =>
    mem_range.mpr (Nat.lt_succ_of_le (le_max' S k hk))
  have hgeom : ∀ n : ℕ, ∑ k ∈ range (n + 1), ((2 : ℝ) ^ k) ^ 2 ≤ 2 * ((2 : ℝ) ^ n) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h4 : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 * ((2 : ℝ) ^ n) ^ 2 := by rw [pow_succ]; ring
      have hnn : 0 ≤ ((2 : ℝ) ^ n) ^ 2 := sq_nonneg _
      linarith
  calc ∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2
      ≤ ∑ k ∈ range (m + 1), ((2 : ℝ) ^ k) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ 2 * ((2 : ℝ) ^ m) ^ 2 := hgeom m
    _ ≤ 2 * M ^ 2 := by gcongr

/-- Majorant for `‖uFill - amplAt‖²` at a fixed cell position `T (CI z a)`. -/
def endAmplMaj (l K : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (B : ℝ) (T : ℕ → ℕ) (ω : T2 L → Label (T2 L)) : ℝ :=
  36 * ∑ k ∈ (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ 8 * B),
    ((2 : ℝ) ^ k)⁻¹ * ∑ z : T2 L,
      if cellPos l v a z = T (cellIdx l v z a).val then
        ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), lineT l v Y g a r z ω
      else 0

/-- Majorant for `‖fill meanM - meanM‖²` at a fixed cell position `T (CI z a)`. -/
def endFlipMaj (l K : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (B : ℝ) (T : ℕ → ℕ) (ω : T2 L → Label (T2 L)) : ℝ :=
  36 * ∑ k ∈ (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ 8 * B),
    ((2 : ℝ) ^ k)⁻¹ * ∑ z : T2 L,
      if cellPos l v a z = T (cellIdx l v z a).val then
        ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), flipLineT l v Y g a r z ω
      else 0

/-- Pointwise bound on `‖Fill.fill N K (U ∘ onLine s) p₀ - U (onLine s p₀)‖²` via `diffT`. -/
lemma endpoint_fill_diffT_le {l K : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hK1 : 1 ≤ K)
    (hK2 : 2 ^ K ≤ 16 * l) (v : T2 L) (a : Fin 2) (bad : T2 L → Prop) (U : T2 L → ℂ)
    (s : T2 L) (hs : cellPos l v a s = 0) (p₀ : ℕ) (_hp₀ : p₀ < lenS l v a s)
    (hgood : ¬bad (onLine l v a s p₀))
    (h4 : 4 * (lineBad l v a K bad s).card ≤ 2 ^ (K - 1))
    (B : ℝ) (hB : ((lineBad l v a K bad s).card : ℝ) ≤ B)
    (hp₀K : p₀ < 2 ^ K) :
    ‖Fill.fill (lineBad l v a K bad s) K (fun q => U (onLine l v a s q)) p₀ - U (onLine l v a s p₀)‖ ^ 2 ≤
      36 * ∑ k ∈ (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ 8 * B),
        ((2 : ℝ) ^ k)⁻¹ *
          ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), diffT l v a bad U (onLine l v a s p₀) r := by
  classical
  have h1 := endpoint_fill_diff_le (lineBad l v a K bad s) K hK1 h4
    (fun q => U (onLine l v a s q)) p₀ B hB
  refine h1.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hkK : k ≤ K := (mem_Icc.mp (mem_filter.mp hk).1).2
  have hanchor : ∑ q ∈ Fill.goodIn (lineBad l v a K bad s) k p₀,
      ‖U (onLine l v a s q) - U (onLine l v a s p₀)‖ ^ 2 ≤
      18 * ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), diffT l v a bad U (onLine l v a s p₀) r := by
    refine anchor_sum hl hL hK2 v a bad U s hs p₀ hgood _ fun q hq => ?_
    obtain ⟨hdiv, hqN⟩ := Fill.mem_goodIn.mp hq
    have hdivK := Fill.block_mono hdiv hkK
    rw [Nat.div_eq_of_lt hp₀K] at hdivK
    have hqK : q < 2 ^ K := (Nat.div_eq_zero_iff.mp hdivK).resolve_left (by positivity)
    have hqgood : ¬bad (onLine l v a s q) := fun hb => hqN (mem_filter.mpr ⟨mem_range.mpr hqK, hb⟩)
    have hdist : |(q : ℤ) - p₀| ≤ (2 ^ k : ℕ) := by
      have hq_blk := Fill.mem_block.mpr hdiv
      have hp_blk := Fill.mem_block.mpr (rfl : p₀ / 2 ^ k = p₀ / 2 ^ k)
      rw [mem_Ico] at hq_blk hp_blk
      rw [abs_le]
      constructor <;> omega
    exact ⟨hqK, hqgood, hdist⟩
  have hmul := mul_le_mul_of_nonneg_left hanchor (show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ k)⁻¹ by positivity)
  linarith

omit [Mesh] in
/-- Integrated bound for `endAmplMaj` over `v` and `Y`. -/
theorem endAmplMaj_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (a : Fin 2)
    (f : Fam L) (B : ℝ) (T : ℕ → ℕ),
    5 ≤ l → C * l ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l → 0 ≤ B →
    (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y, Integrable (endAmplMaj l K v Y (f Y) a B T) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, endAmplMaj l K v Y (f Y) a B T ω ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (B ^ 2 / (l : ℝ)) * kinG f) := by
  obtain ⟨D, hD, H⟩ := gap_mean
  refine ⟨10000 * D + 16, by positivity, ?_⟩
  intro _ L _ l K a f B T hl hCL hK1 hK2 hB hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hK := kinG_nonneg f
  set S := (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ 8 * B) with hS
  have hi_term : ∀ v Y k z, Integrable (fun ω =>
      if cellPos l v a z = T (cellIdx l v z a).val then
        ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), lineT l v Y (f Y) a r z ω else 0) (allMeasure _ _) := by
    intro v Y k z
    by_cases hp : cellPos l v a z = T (cellIdx l v z a).val
    · simp only [ite_eq_left hp]
      exact integrable_finsetSum _ fun r _ => (integral_lineT l v Y (f Y) (hf Y) a r z).1
    · simp only [ite_eq_right hp]
      exact integrable_zero _ _ _
  have hi : ∀ v Y, Integrable (endAmplMaj l K v Y (f Y) a B T) (allMeasure _ _) := fun v Y =>
    (integrable_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun z _ => hi_term v Y k z).const_mul _).const_mul _
  refine ⟨hi, ?_⟩
  have hL_ge : l ≤ L := by
    have : (l : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  have hcnt : ∀ z : T2 L,
      ((univ.filter fun v : T2 L => cellPos l v a z = T (cellIdx l v z a).val).card : ℝ) ≤
        (1 / (l : ℝ)) * (L : ℝ) ^ 2 := by
    intro z
    have hc := count_pos (by omega : 1 ≤ l) hL_ge a z T
    have hr : ((l * (univ.filter fun v : T2 L => cellPos l v a z = T (cellIdx l v z a).val).card : ℕ) : ℝ) ≤
        ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hr
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have heq_int : ∀ v Y, ∫ ω, endAmplMaj l K v Y (f Y) a B T ω ∂allMeasure _ _ =
      36 * ∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ z : T2 L,
        if cellPos l v a z = T (cellIdx l v z a).val then
          ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), ∫ ω, lineT l v Y (f Y) a r z ω ∂allMeasure _ _
        else 0 := by
    intro v Y
    unfold endAmplMaj
    rw [integral_const_mul, integral_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun z _ => hi_term v Y k z).const_mul _]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun z _ => hi_term v Y k z]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    by_cases hp : cellPos l v a z = T (cellIdx l v z a).val
    · simp only [ite_eq_left hp]
      exact integral_finsetSum _ fun r _ => (integral_lineT l v Y (f Y) (hf Y) a r z).1
    · simp only [ite_eq_right hp, integral_zero]
  simp_rw [heq_int]
  have hswap : ∑ v : T2 L, ∑ Y : Finset (T2 L), 36 * ∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ z : T2 L,
        (if cellPos l v a z = T (cellIdx l v z a).val then
          ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), ∫ ω, lineT l v Y (f Y) a r z ω ∂allMeasure _ _ else 0) =
      36 * ∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L,
        (if cellPos l v a z = T (cellIdx l v z a).val then
          ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), ∫ ω, lineT l v Y (f Y) a r z ω ∂allMeasure _ _ else 0) := by
    simp only [← mul_sum]
    congr 1
    rw [← sum_product', sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_product]
  rw [hswap]
  have hper_k : ∀ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L,
      (if cellPos l v a z = T (cellIdx l v z a).val then
        ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), ∫ ω, lineT l v Y (f Y) a r z ω ∂allMeasure _ _ else 0) ≤
      (L : ℝ) ^ 2 * (D / (l : ℝ) * ((2 : ℝ) ^ k) ^ 2 * kinG f) := by
    intro k hk
    have hkK : k ≤ K := (mem_Icc.mp (mem_filter.mp hk).1).2
    have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ 16 * (l : ℝ) := by
      have : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hkK
      exact_mod_cast (this.trans hK2)
    have hD2k : D * ((2 ^ k : ℕ) : ℝ) ≤ L := by nlinarith
    have hcnt' : ∀ x : T2 L,
        ((@Finset.filter (T2 L) (fun v => cellPos l v a x = T (cellIdx l v x a).val)
          (fun _ => Classical.propDecidable _) univ).card : ℝ) ≤ 1 / (l : ℝ) * (L : ℝ) ^ 2 := by
      intro x
      have heq : (@Finset.filter (T2 L) (fun v => cellPos l v a x = T (cellIdx l v x a).val)
          (fun _ => Classical.propDecidable _) univ) =
          univ.filter (fun v => cellPos l v a x = T (cellIdx l v x a).val) := by
        ext v; simp
      rw [heq]; exact hcnt x
    have hg := H L l (2 ^ k) a f (fun v z => cellPos l v a z = T (cellIdx l v z a).val) (1 / (l : ℝ))
      Nat.one_le_two_pow hD2k hf (by positivity : (0 : ℝ) ≤ 1 / (l : ℝ)) hcnt'
    have hg_eq : (∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L,
        if cellPos l v a z = T (cellIdx l v z a).val then
          ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), ∫ ω, lineT l v Y (f Y) a r z ω ∂allMeasure _ _ else 0) ≤
        (L : ℝ) ^ 2 * (D * (1 / (l : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ 3 * kinG f) := by
      refine le_trans (le_of_eq ?_) hg
      refine sum_congr rfl fun v _ => sum_congr rfl fun Y _ => sum_congr rfl fun z _ => ?_
      by_cases hp : cellPos l v a z = T (cellIdx l v z a).val <;> simp [hp]
    refine (mul_le_mul_of_nonneg_left hg_eq (by positivity)).trans (le_of_eq ?_)
    have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast; field_simp
  have hsum_k := sum_le_sum hper_k
  calc 36 * ∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * _
      ≤ 36 * ∑ k ∈ S, (L : ℝ) ^ 2 * (D / (l : ℝ) * ((2 : ℝ) ^ k) ^ 2 * kinG f) :=
        mul_le_mul_of_nonneg_left hsum_k (by norm_num)
    _ = (L : ℝ) ^ 2 * (36 * D / (l : ℝ) * (∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2) * kinG f) := by
        simp only [← mul_sum, ← sum_mul]; ring
    _ ≤ (L : ℝ) ^ 2 * (36 * D / (l : ℝ) * (2 * (8 * B) ^ 2) * kinG f) := by
        gcongr
        exact sum_sq_two_pow_le K (8 * B) (by positivity)
    _ = (L : ℝ) ^ 2 * (4608 * D * (B ^ 2 / (l : ℝ)) * kinG f) := by ring
    _ ≤ (L : ℝ) ^ 2 * ((10000 * D + 16) * (B ^ 2 / (l : ℝ)) * kinG f) := by
        have : 0 ≤ (L : ℝ) ^ 2 * ((B ^ 2 / (l : ℝ)) * kinG f) := by positivity
        nlinarith

omit [Mesh] in
/-- Integrated bound for `endFlipMaj` over `v` and `Y`. -/
theorem endFlipMaj_sum : ∃ C : ℝ, 0 < C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (l K : ℕ) (a : Fin 2)
    (f : Fam L) (B : ℝ) (T : ℕ → ℕ),
    5 ≤ l → C * l ≤ L → 4 * l ≤ 2 ^ K → 2 ^ K ≤ 16 * l → 0 ≤ B →
    (∀ Y, IsHoleFamily Y (f Y)) →
    (∀ v Y, Integrable (endFlipMaj l K v Y (f Y) a B T) (allMeasure _ _)) ∧
    ∑ v : T2 L, ∑ Y : Finset (T2 L), ∫ ω, endFlipMaj l K v Y (f Y) a B T ω ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (C * (B ^ 2 / (l : ℝ)) * kinG f) := by
  obtain ⟨D, hD, H⟩ := flip_gap_mean_weight
  refine ⟨10000 * D + 40, by positivity, ?_⟩
  intro _ L _ l K a f B T hl hCL hK1 hK2 hB hf
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hK := kinG_nonneg f
  set S := (Icc 1 K).filter (fun k => ((2 ^ k : ℕ) : ℝ) ≤ 8 * B) with hS
  have hL_r : ∀ k ∈ S, ∀ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), (|r| : ℤ) + 3 < L := by
    intro k hk r hr
    have hkK : k ≤ K := (mem_Icc.mp (mem_filter.mp hk).1).2
    have h2k : 2 ^ k ≤ 16 * l := (Nat.pow_le_pow_right (by norm_num) hkK).trans hK2
    have hr' := abs_le.mpr (mem_Icc.mp hr)
    have hLbig : 16 * l + 4 ≤ L := by
      have : (16 : ℝ) * l + 4 ≤ L := by nlinarith
      exact_mod_cast this
    omega
  have hi_term : ∀ v Y, ∀ k ∈ S, ∀ z : T2 L, Integrable (fun ω =>
      if cellPos l v a z = T (cellIdx l v z a).val then
        ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), flipLineT l v Y (f Y) a r z ω else 0) (allMeasure _ _) := by
    intro v Y k hk z
    by_cases hp : cellPos l v a z = T (cellIdx l v z a).val
    · simp only [ite_eq_left hp]
      exact integrable_finsetSum _ fun r hr => (integral_flipLineT v Y (f Y) (hf Y) a r z (hL_r k hk r hr)).1
    · simp only [ite_eq_right hp]
      exact integrable_zero _ _ _
  have hi : ∀ v Y, Integrable (endFlipMaj l K v Y (f Y) a B T) (allMeasure _ _) := fun v Y =>
    (integrable_finsetSum _ fun k hk =>
      (integrable_finsetSum _ fun z _ => hi_term v Y k hk z).const_mul _).const_mul _
  refine ⟨hi, ?_⟩
  have hL_ge : l ≤ L := by
    have : (l : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  let q : T2 L → T2 L → ℝ := fun v z => if cellPos l v a z = T (cellIdx l v z a).val then 1 else 0
  have hq0 : ∀ v z, 0 ≤ q v z := fun v z => by dsimp [q]; split_ifs <;> norm_num
  have hqsum : ∀ z, ∑ v : T2 L, q v z ≤ (1 / (l : ℝ)) * (L : ℝ) ^ 2 := by
    intro z
    dsimp [q]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have hc := count_pos (by omega : 1 ≤ l) hL_ge a z T
    have hr : ((l * (univ.filter fun v : T2 L => cellPos l v a z = T (cellIdx l v z a).val).card : ℕ) : ℝ) ≤
        ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at hr; linarith
  have heq_int : ∀ v Y, ∫ ω, endFlipMaj l K v Y (f Y) a B T ω ∂allMeasure _ _ =
      36 * ∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ z : T2 L, q v z *
        ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), ∫ ω, flipLineT l v Y (f Y) a r z ω ∂allMeasure _ _ := by
    intro v Y
    unfold endFlipMaj
    rw [integral_const_mul, integral_finsetSum _ fun k hk =>
      (integrable_finsetSum _ fun z _ => hi_term v Y k hk z).const_mul _]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, integral_finsetSum _ fun z _ => hi_term v Y k hk z]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    dsimp [q]
    by_cases hp : cellPos l v a z = T (cellIdx l v z a).val
    · simp only [ite_eq_left hp, one_mul]
      exact integral_finsetSum _ fun r hr => (integral_flipLineT v Y (f Y) (hf Y) a r z (hL_r k hk r hr)).1
    · simp only [ite_eq_right hp, zero_mul, integral_zero]
  simp_rw [heq_int]
  have hswap : ∑ v : T2 L, ∑ Y : Finset (T2 L), 36 * ∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ z : T2 L,
        q v z * ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), ∫ ω, flipLineT l v Y (f Y) a r z ω ∂allMeasure _ _ =
      36 * ∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L,
        q v z * ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), ∫ ω, flipLineT l v Y (f Y) a r z ω ∂allMeasure _ _ := by
    simp only [← mul_sum]
    congr 1
    rw [← sum_product', sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_product]
  rw [hswap]
  have hper_k : ∀ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * ∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ z : T2 L,
      q v z * ∑ r ∈ Icc (-((2 ^ k : ℕ) : ℤ)) (2 ^ k : ℕ), ∫ ω, flipLineT l v Y (f Y) a r z ω ∂allMeasure _ _ ≤
      (L : ℝ) ^ 2 * (D / (l : ℝ) * ((2 : ℝ) ^ k) ^ 2 * kinG f) := by
    intro k hk
    have hkK : k ≤ K := (mem_Icc.mp (mem_filter.mp hk).1).2
    have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ 16 * (l : ℝ) := by
      have : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hkK
      exact_mod_cast (this.trans hK2)
    have hD2k : D * ((2 ^ k : ℕ) : ℝ) ≤ L := by nlinarith
    have hg := H L l (2 ^ k) a f q (1 / (l : ℝ)) Nat.one_le_two_pow hD2k hf (by positivity) hq0 hqsum
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans (le_of_eq ?_)
    have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast; field_simp
  have hsum_k := sum_le_sum hper_k
  calc 36 * ∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * _
      ≤ 36 * ∑ k ∈ S, (L : ℝ) ^ 2 * (D / (l : ℝ) * ((2 : ℝ) ^ k) ^ 2 * kinG f) :=
        mul_le_mul_of_nonneg_left hsum_k (by norm_num)
    _ = (L : ℝ) ^ 2 * (36 * D / (l : ℝ) * (∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2) * kinG f) := by
        simp only [← mul_sum, ← sum_mul]; ring
    _ ≤ (L : ℝ) ^ 2 * (36 * D / (l : ℝ) * (2 * (8 * B) ^ 2) * kinG f) := by
        gcongr
        exact sum_sq_two_pow_le K (8 * B) (by positivity)
    _ = (L : ℝ) ^ 2 * (4608 * D * (B ^ 2 / (l : ℝ)) * kinG f) := by ring
    _ ≤ (L : ℝ) ^ 2 * ((10000 * D + 40) * (B ^ 2 / (l : ℝ)) * kinG f) := by
        have : 0 ≤ (L : ℝ) ^ 2 * ((B ^ 2 / (l : ℝ)) * kinG f) := by positivity
        nlinarith

end EndpointFill

end SquareTJ.Large31
