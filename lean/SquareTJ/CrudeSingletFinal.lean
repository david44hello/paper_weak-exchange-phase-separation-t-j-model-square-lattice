-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletFinalDraw
import Mathlib

/-!
# Proposition 4.1 from its parts (`SquareTJ.CrudeSingletFinal`)

`singletBound_of`: `Crude55.SingletBound` follows from `CellBound`, `Transfer` and `Crowded`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Classical

variable {L : ℕ} [NeZero L]

lemma partCrowdedKinetic_nonneg {p l : ℕ} (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ)
    (f : Wave .d2 L) : 0 ≤ partCrowdedKinetic p l P χ f := by
  unfold partCrowdedKinetic
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs <;> positivity

lemma dense_flip_nonneg {p l b : ℕ} [NeZero p] (P : PartDraw .d2 L p l) (κ : ℝ)
    (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    0 ≤ partDenseKinetic p l P κ χ f ω + partRegularFlipG p l b P κ χ f ω := by
  refine add_nonneg ?_ ?_
  · unfold partDenseKinetic
    refine Finset.sum_nonneg fun _ _ => ?_
    dsimp only
    split_ifs
    · refine Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · exact le_rfl
    · exact le_rfl
  · unfold partRegularFlipG
    refine Finset.sum_nonneg fun _ _ => ?_
    dsimp only
    split_ifs
    · refine Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
        split_ifs <;> positivity
      · exact le_rfl
    · exact le_rfl

/-- The mean over the partition: each triple lies in one cell with the probability at least `2 / 5`. -/
theorem singletSum_le_mean {m p : ℕ} (hm : 1 ≤ m) (hp : CellParams L p (20 * m))
    (h2l : 2 * (20 * m) ≤ L) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) :
    Crude55.singletSum m χ f ≤ 5 / 2 * (uniformLaw (PartDraw .d2 L p (20 * m))).mean
      fun P => 1600 * aloneSing P χ f + 729 * crowdedWt P χ f := by
  let π := uniformLaw (PartDraw .d2 L p (20 * m))
  let free : Sites .d2 L → PartDraw .d2 L p (20 * m) → ℝ := fun y P =>
    if BoxFree (4 * m) p (20 * m) y P then (1 : ℝ) else 0
  let w : Sites .d2 L × Sites .d2 L → ℝ := fun e =>
    χ e.1 ^ 2 * Crude55.windowSinglet m e.1 e.2 f
  have hw : ∀ e, 0 ≤ w e := fun e => mul_nonneg (sq_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Crude.singletIn_nonneg _ _ _ f))
  have h1 : Crude55.singletSum m χ f ≤
      ∑ e ∈ bonds .d2 L Finset.univ, 5 / 2 * (w e * π.mean (free e.2)) := by
    unfold Crude55.singletSum
    refine Finset.sum_le_sum fun e _ => ?_
    have hprob := prob_box_same_ge hm hp e.2
    have := mul_le_mul_of_nonneg_left hprob (hw e)
    change w e ≤ 5 / 2 * (w e * π.mean (free e.2))
    change w e * (2 / 5) ≤ w e * π.mean (free e.2) at this
    linarith
  have h2 : ∑ e ∈ bonds .d2 L Finset.univ, 5 / 2 * (w e * π.mean (free e.2)) =
      5 / 2 * π.mean fun P => ∑ e ∈ bonds .d2 L Finset.univ, w e * free e.2 P := by
    rw [← Finset.mul_sum, Law.mean_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ => (π.mean_scale (w e) (free e.2)).symm
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (π.mean_le fun P _ => ?_) (by norm_num))
  exact draw_le hm hp h2l P χ f

/-- **Proposition 4.1** from the bound for one cell, the transfer to the torus and (3.2). -/
theorem singletBound_of (hcell : CellBound) (htr : Transfer) (hcr : Crowded) :
    Crude55.SingletBound := by
  obtain ⟨C₁, hC₁, hcell⟩ := hcell
  obtain ⟨C₂, hC₂, hcr⟩ := hcr
  refine ⟨1000 * (12800 * C₁ + 729 * C₂), by positivity, fun δ hδ hδ4 => ?_⟩
  obtain ⟨b₀, hb₀, hcell⟩ := hcell δ hδ hδ4
  refine ⟨b₀, fun b hb => ?_⟩
  obtain ⟨l₀, hcell⟩ := hcell b hb
  refine ⟨max l₀ 1, fun m hm p L _ _ hmL hp χ hχ K hK hlip f => ?_⟩
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hl₀ : l₀ ≤ 20 * m := ((le_max_left _ _).trans hm).trans (by omega)
  have h2l : 2 * (20 * m) ≤ L := by omega
  have h100 : 100 * (20 * m) ≤ L := by omega
  let D : PartDraw .d2 L p (20 * m) → ℝ := fun P =>
    ∫ ω, (partDenseKinetic p (20 * m) P ((Real.log ((20 * m : ℕ) : ℝ))⁻¹ ^ 3) χ f ω +
      partRegularFlipG p (20 * m) b P ((Real.log ((20 * m : ℕ) : ℝ))⁻¹ ^ 3) χ f ω)
        ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))
  let A : PartDraw .d2 L p (20 * m) → ℝ := fun P => partCrowdedKinetic p (20 * m) P χ f
  let E : ℝ := ∑ e ∈ bonds .d2 L Finset.univ, Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f
  let O : ℝ := occupation .d2
    (thicken .d2 (100 * (m : ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => Absorb.weightedOrdCost_nonneg _ _ _ _ _
  have hO : 0 ≤ O := Finset.sum_nonneg fun _ _ => by positivity
  have hD : ∀ P, 0 ≤ D P := fun P => integral_nonneg fun ω => dense_flip_nonneg P _ χ f ω
  have hA : ∀ P, 0 ≤ A P := fun P => partCrowdedKinetic_nonneg P χ f
  have hdraw : ∀ P : PartDraw .d2 L p (20 * m),
      1600 * aloneSing P χ f + 729 * crowdedWt P χ f ≤
      400 * (12800 * C₁ + 729 * C₂) * (m : ℝ) ^ 2 * (A P + D P) +
        400 * (12800 * C₁ + 729 * C₂) * (m : ℝ) ^ 2 * (δ * E + K ^ 2 * O) := by
    intro P
    have h1 : aloneSing P χ f ≤ 8 * C₁ * ((20 * m : ℕ) : ℝ) ^ 2 * (D P + δ * E) :=
      htr C₁ δ b (20 * m) hC₁ hδ.le (hb₀.trans hb) (by omega) (hcell (20 * m) hl₀) p L hp h100 χ hχ f P
    have h2 : crowdedWt P χ f ≤ C₂ * ((20 * m : ℕ) : ℝ) ^ 2 * (A P + K ^ 2 * O) := by
      have h := hcr p (20 * m) L (by omega) hp h100 χ hχ K hK hlip f P
      have hr : 5 * ((20 * m : ℕ) : ℝ) = 100 * (m : ℝ) := by push_cast; ring
      rw [hr] at h
      exact h
    have hcast : ((20 * m : ℕ) : ℝ) ^ 2 = 400 * (m : ℝ) ^ 2 := by push_cast; ring
    rw [hcast] at h1 h2
    have hAP := hA P
    have hDP := hD P
    have hδE : 0 ≤ δ * E := mul_nonneg hδ.le hE
    have hKO : 0 ≤ K ^ 2 * O := mul_nonneg (sq_nonneg _) hO
    have i1 : 0 ≤ C₁ * (m : ℝ) ^ 2 * (A P + K ^ 2 * O) := by positivity
    have i2 : 0 ≤ C₂ * (m : ℝ) ^ 2 * (D P + δ * E) := by positivity
    nlinarith
  have hmean := (uniformLaw (PartDraw .d2 L p (20 * m))).mean_le fun P _ => hdraw P
  have hrhs : (uniformLaw (PartDraw .d2 L p (20 * m))).mean (fun P =>
      400 * (12800 * C₁ + 729 * C₂) * (m : ℝ) ^ 2 * (A P + D P) +
        400 * (12800 * C₁ + 729 * C₂) * (m : ℝ) ^ 2 * (δ * E + K ^ 2 * O)) =
      400 * (12800 * C₁ + 729 * C₂) * (m : ℝ) ^ 2 *
        (uniformLaw (PartDraw .d2 L p (20 * m))).mean (fun P => A P + D P) +
        400 * (12800 * C₁ + 729 * C₂) * (m : ℝ) ^ 2 * (δ * E + K ^ 2 * O) := by
    rw [Law.mean_add, Law.mean_scale, Law.mean_const]
  rw [hrhs] at hmean
  have hX : (uniformLaw (PartDraw .d2 L p (20 * m))).mean (fun P => A P + D P) =
      partRemainderXMean2D p (20 * m) b χ f := rfl
  rw [hX] at hmean
  have h := singletSum_le_mean hm1 hp h2l χ f
  change _ ≤ _ * (partRemainderXMean2D p (20 * m) b χ f + δ * E + K ^ 2 * O)
  refine h.trans ((mul_le_mul_of_nonneg_left hmean (by norm_num)).trans (le_of_eq ?_))
  ring

end SquareTJ.CrudeSinglet
