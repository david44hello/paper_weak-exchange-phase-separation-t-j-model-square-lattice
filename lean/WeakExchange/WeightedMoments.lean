-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.FiniteMoments
import Mathlib

/-! # Finite probability laws supported on outcomes of positive density -/

@[expose] public section
noncomputable section
namespace WeakExchange.Moments
open MeasureTheory Filter
open scoped ENNReal

theorem weighted_law {X ι : Type} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    {w : X → ℝ} (hm : Measurable w) (hn : ∀ x, 0 ≤ w x) (hw : Integrable w μ)
    (he : ∫ x, w x ∂μ = 1) (f : ι → X → ℝ) (hf : ∀ j, Integrable (fun x => w x * f j x) μ) :
    ∃ (n : ℕ) (π : Law (Fin n)) (x : Fin n → X), (∀ i, 0 < w (x i)) ∧
      ∀ j, π.mean (fun i => f j (x i)) = ∫ y, w y * f j y ∂μ := by
  let v := fun x => ENNReal.ofReal (w x)
  have hv : Measurable v := hm.ennreal_ofReal
  have hfin : ∀ᵐ x ∂μ, v x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have ht (x) : (v x).toReal = w x := ENNReal.toReal_ofReal (hn x)
  have : IsProbabilityMeasure (μ.withDensity v) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    unfold v
    rw [← ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ hn),he,ENNReal.ofReal_one]
  have hpos : ∀ᵐ x ∂μ.withDensity v, x ∈ {z | 0 < w z} := by
    rw [ae_withDensity_iff hv]
    exact ae_of_all _ fun x hx => lt_of_not_ge fun h => hx (ENNReal.ofReal_eq_zero.mpr h)
  have hi (j) : Integrable (f j) (μ.withDensity v) := by
    rw [integrable_withDensity_iff hv hfin]
    simp only [ht]
    simpa only [mul_comm] using hf j
  obtain ⟨n,π,x,hx,hj⟩ := finite_law hi hpos
  refine ⟨n,π,x,hx,fun j => ?_⟩
  rw [hj,integral_withDensity_eq_integral_toReal_smul hv hfin]
  simp only [ht,smul_eq_mul]

end WeakExchange.Moments
