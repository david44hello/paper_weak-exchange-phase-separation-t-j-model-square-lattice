-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Bounds
import Mathlib

/-! # Comparing exchanges at a proposed endpoint above the critical density -/
@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

/-- For any proposed rescaled endpoint above the critical value, choose
the comparison ratio first and then a positive lower-bound tolerance.
Neither depends on the exchange that will tend to zero. -/
theorem choose_comparison (d : Dim) {b : ℝ} (hb : rhoStarConst d < b) :
    ∃ t ζ : ℝ, 1 < t ∧ 0 < ζ ∧
      exchangeDensity d.toNat * (t - 1) <
      ((kappaConst d - ζ) * t ^ costExp d - kappaConst d) * b := by
  have hκ := Sec1.kappaConst_pos d
  have hρ := Sec1.rhoStarConst_pos d
  have hb' := hρ.trans hb
  have ha : exchangeDensity d.toNat = costExp d * kappaConst d * rhoStarConst d :=
    (div_eq_iff hρ.ne').mp (Sec1.exchangeDensity_div_rhoStar d)
  have hs : exchangeDensity d.toNat / (kappaConst d * b) < costExp d := by
    rw [div_lt_iff₀ (by positivity), ha, ← mul_assoc]
    exact mul_lt_mul_of_pos_left hb (mul_pos (cost_pos d) hκ)
  have hf : HasDerivAt (fun t : ℝ => t ^ costExp d) (costExp d) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := costExp d) (Or.inl one_ne_zero)
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  obtain ⟨t, ht, hslope⟩ :=
    ((eventually_mem_nhdsWithin).and (hlim.eventually (lt_mem_nhds hs))).exists
  change 1 < t at ht
  change exchangeDensity d.toNat / (kappaConst d * b) <
    slope (fun u : ℝ => u ^ costExp d) 1 t at hslope
  rw [slope_def_field, Real.one_rpow, div_lt_div_iff₀ (by positivity) (sub_pos.mpr ht)] at hslope
  let f (z : ℝ) := ((kappaConst d - z) * t ^ costExp d - kappaConst d) * b
  have hstrict : exchangeDensity d.toNat * (t - 1) < f 0 := by
    unfold f
    linarith
  have hcont : Continuous f := by unfold f; fun_prop
  have htend : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hcont.continuousWithinAt
  obtain ⟨ζ, hζ, hζ'⟩ :=
    (eventually_mem_nhdsWithin.and (htend.eventually (lt_mem_nhds hstrict))).exists
  exact ⟨t, ζ, ht, hζ, hζ'⟩

lemma below_edge (d : Dim) {J ν : ℝ} (hJ : 0 < J) (hν : 0 < ν) (hν' : ν < 1) :
    0 < cutoff d J ν ∧ cutoff d J ν ≤ rhoStarConst d * J ^ densExp d := by
  have hρ := Sec1.rhoStarConst_pos d
  change 0 < (1 - ν) * rhoStarConst d * J ^ densExp d ∧
    (1 - ν) * rhoStarConst d * J ^ densExp d ≤ _
  rw [mul_assoc]
  exact ⟨mul_pos (sub_pos.mpr hν') (by positivity),
    mul_le_of_le_one_left (by positivity) (by linarith)⟩

/-- Two-sided estimate for the scaled right derivative from a single
nontrivial straight interval and the finite-volume bounds in the limit. -/
theorem slope_bounds {d : Dim} {J ζ ν : ℝ} (hJ : 0 < J) (hν : 0 < ν) (hν' : ν < 1)
    (hv : VolumeBounds d J ζ) (hl : AffineAt d J ν) :
    kappaConst d - ζ ≤ chemical d J * (J ^ costExp d)⁻¹ ∧
    chemical d J * (J ^ costExp d)⁻¹ ≤ kappaConst d := by
  obtain ⟨hpos, hupper⟩ := below_edge d hJ hν hν'
  have heq := hl.2.2 _ ⟨hpos.le, le_rfl⟩
  have lo := hv.1 _ hl.2.1
  have hi := hv.2 _ ⟨hpos.le, hupper⟩
  rw [heq, ← mul_assoc, mul_comm _ (chemical d J)] at lo hi
  exact ⟨le_of_mul_le_mul_right lo hpos, le_of_mul_le_mul_right hi hpos⟩

lemma rescaled_comparison {d : Dim} {J t ζ x : ℝ} (hJ : 0 < J) (ht : 1 < t)
    (tj : HasEnergyLimit d J) (tt : HasEnergyLimit d (t * J))
    (hx : x ∈ linearEnds d J)
    (hs : chemical d J * (J ^ costExp d)⁻¹ ≤ kappaConst d)
    (hv : VolumeBounds d (t * J) ζ) :
    ((kappaConst d - ζ) * t ^ costExp d - kappaConst d) * (x * (J ^ densExp d)⁻¹)
      ≤ exchangeDensity d.toNat * (t - 1) := by
  have ht' := zero_lt_one.trans ht
  have hc := compare_exchange hJ (le_mul_of_one_le_left hJ.le ht.le) tj tt hx.1
  rw [hx.2 x ⟨hx.1.1, le_rfl⟩] at hc
  have hlo := hv.1 x hx.1
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), Real.mul_rpow ht'.le hJ.le] at hlo
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hs
  have hdiff : ((kappaConst d - ζ) * t ^ costExp d - kappaConst d) * x * J ^ costExp d ≤
      exchangeDensity d.toNat * (t - 1) * J := by
    linarith only [hlo, hc, mul_le_mul_of_nonneg_right hs hx.1.1]
  apply le_of_mul_le_mul_right _ hJ
  have hp : (J ^ densExp d)⁻¹ * J = J ^ costExp d := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]
    exact (scale_product d hJ).symm
  rw [mul_assoc _ (x * _), mul_assoc x, hp, ← mul_assoc]
  exact hdiff

end WeakExchange
