-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Separation
public import Mathlib.Analysis.Convex.Deriv
import Mathlib

/-! # Supporting lines and the pressure criterion in Section 2

The slope and pressure below are per lattice site, before the paper's
change of units. In particular, the slope is multiplied by R² to recover m.
-/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

def Supports (f : ℝ → ℝ) (x m : ℝ) : Prop :=
  ∀ y ∈ Set.Icc (0 : ℝ) 1, f x + m * (y - x) ≤ f y

def pressure (f : ℝ → ℝ) (x m : ℝ) : ℝ := m * x - f x

lemma support_exists {f : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc 0 1) f)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ∃ m, Supports f x m := by
  have hi : x ∈ interior (Set.Icc (0:ℝ) 1) := by rwa [interior_Icc]
  refine ⟨derivWithin f (Set.Ioi x) x, ?_⟩
  intro y hy
  rcases lt_trichotomy y x with h|rfl|h
  · have hs := (hc.slope_le_leftDeriv_of_mem_interior hy hi h).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · simp
  · have hs := hc.rightDeriv_le_slope_of_mem_interior hi hy h
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith

variable {d : Dim} {J x m : ℝ}

lemma pressure_nonneg (h : Supports (energy d J) x m) : 0 ≤ pressure (energy d J) x m := by
  have hu := h 0 ⟨le_rfl, zero_le_one⟩
  rw [energy_zero] at hu
  unfold pressure
  linarith

lemma straight_of_zero (hc : ConvexOn ℝ (Set.Icc 0 1) (energy d J))
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (h : Supports (energy d J) x m)
    (hz : pressure (energy d J) x m = 0) :
    ∀ y ∈ Set.Icc (0:ℝ) x, energy d J y = m * y := by
  have he : energy d J x = m * x := (sub_eq_zero.mp hz).symm
  intro y hy
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1, hy.2.trans hx.2.le⟩
  refine le_antisymm ?_ (by linarith [h y hy'])
  rcases hy.1.eq_or_lt with h0|h0
  · rw [← h0, energy_zero, mul_zero]
  have hs := hc.slope_mono (x := 0) ⟨le_rfl, zero_le_one⟩ (a := y) (b := x)
    ⟨hy', h0.ne'⟩ ⟨⟨hx.1.le, hx.2.le⟩, hx.1.ne'⟩ hy.2
  rw [slope_def_field, slope_def_field, energy_zero, he, sub_zero, sub_zero,
    sub_zero, sub_zero, mul_div_cancel_right₀ _ hx.1.ne', div_le_iff₀ h0] at hs
  exact hs

lemma chemical_of_straight (hx : 0 < x)
    (he : ∀ y ∈ Set.Icc (0:ℝ) x, energy d J y = m * y) :
    HasDerivWithinAt (energy d J) m (Set.Ici 0) 0 ∧ chemical d J = m := by
  have hlin : HasDerivAt (fun u : ℝ => m * u) m 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul m
  have hder : HasDerivWithinAt (energy d J) m (Set.Ici 0) 0 := by
    apply hlin.hasDerivWithinAt.congr_of_eventuallyEq _ (he 0 ⟨le_rfl, hx.le⟩)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy hy'
    exact he y ⟨hy, le_of_lt hy'⟩
  exact ⟨hder, hder.derivWithin (uniqueDiffWithinAt_Ici 0)⟩

theorem affine_of_pressure {ν : ℝ}
    (hc : ConvexOn ℝ (Set.Icc 0 1) (energy d J))
    (hx : cutoff d J ν ∈ Set.Ioo (0:ℝ) 1)
    (h : Supports (energy d J) (cutoff d J ν) m)
    (hz : pressure (energy d J) (cutoff d J ν) m = 0) : AffineAt d J ν := by
  have he := straight_of_zero hc hx h hz
  obtain ⟨hd, hμ⟩ := chemical_of_straight hx.1 he
  exact ⟨hμ.symm ▸ hd, ⟨hx.1.le, hx.2.le⟩, fun y hy => by rw [hμ, he y hy]⟩

/-- The two chord estimates for the scaled slope, equation (2.4). -/
lemma support_bounds {ν ζ : ℝ} (hj : 0 < J) (hp : 0 < ν) (hl : ν < 1)
    (hz : 0 < ζ) (hcut : rhoStarConst d * J ^ densExp d ≤ 1)
    (hv : VolumeBounds d J ζ) (h : Supports (energy d J) (cutoff d J ν) m) :
    kappaConst d - ζ ≤ (J ^ costExp d)⁻¹ * m ∧
    (J ^ costExp d)⁻¹ * m ≤ kappaConst d + ζ / ν := by
  obtain ⟨hx, hxy⟩ := below_edge d hj hp hl
  let y := rhoStarConst d * J ^ densExp d
  have hy : 0 < y := hx.trans_le hxy
  have hxy' : cutoff d J ν = (1 - ν) * y := mul_assoc _ _ _
  have hlow := hv.1 _ ⟨hx.le, hxy.trans hcut⟩
  have hupp := hv.2 y ⟨hy.le, le_rfl⟩
  have hpr := pressure_nonneg h
  unfold pressure at hpr
  constructor
  · apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc (J ^ costExp d)⁻¹]
    exact hlow.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp hpr) (by positivity))
  · have hs := mul_le_mul_of_nonneg_left (h y ⟨hy.le, hcut⟩)
      (show 0 ≤ (J ^ costExp d)⁻¹ by positivity)
    rw [hxy'] at hs hlow
    apply le_of_mul_le_mul_right _ (mul_pos hp hy)
    rw [add_mul, ← mul_assoc (ζ / ν), div_mul_cancel₀ _ hp.ne']
    linarith only [hs, hlow, hupp, mul_pos (mul_pos hz hp) hy]

end WeakExchange
