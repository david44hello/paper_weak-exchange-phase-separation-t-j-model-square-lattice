-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Separation
public import WeakExchange.Continuity
import Mathlib

/-! # The limiting chemical potential and the critical density -/

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardFerro HubbardSurface

lemma small_affine {d : Dim} (ha : AffineLaw d) {ν : ℝ} (hp : 0 < ν) (hl : ν < 1) :
    ∀ᶠ J : ℝ in 𝓝[>] 0, AffineAt d J ν := by
  obtain ⟨c, hc, h⟩ := ha ν hp hl
  have he : ∀ᶠ J : ℝ in 𝓝[>] 0, J < c := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
  filter_upwards [self_mem_nhdsWithin, he] with J hJ hJ'
  exact h J hJ hJ'.le

variable {d : Dim}

theorem scaled_slope_bounds (ht : ∀ᶠ J in 𝓝[>] (0 : ℝ), HasEnergyLimit d J)
    (ha : AffineLaw d) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ J in 𝓝[>] (0 : ℝ), kappaConst d - ζ ≤ chemical d J * (J ^ costExp d)⁻¹ ∧
      chemical d J * (J ^ costExp d)⁻¹ ≤ kappaConst d := by
  have hp : (0:ℝ) < 1 / 2 := by norm_num
  have hl : (1:ℝ) / 2 < 1 := by norm_num
  filter_upwards [self_mem_nhdsWithin, ht, small_affine ha hp hl, volume_bounds d hζ] with
    J hj hjt hjl hjv
  exact slope_bounds hj hp hl (hjv hjt) hjl

theorem chemical_limit (ht : ∀ᶠ J in 𝓝[>] (0 : ℝ), HasEnergyLimit d J)
    (ha : AffineLaw d) :
    Tendsto (fun J : ℝ => chemical d J * J ^ (-(2 : ℝ) / (d.toReal + 2)))
      (𝓝[>] 0) (𝓝 (kappaConst d)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [self_mem_nhdsWithin, scaled_slope_bounds ht ha (half_pos he)] with J hj h
  change 0 < J at hj
  rw [neg_div, Real.rpow_neg hj.le, Real.dist_eq, abs_lt]
  change -ε < chemical d J * (J ^ costExp d)⁻¹ - kappaConst d ∧
    chemical d J * (J ^ costExp d)⁻¹ - kappaConst d < ε
  constructor <;> linarith [h.1, h.2]

lemma endpoint_lower (ha : AffineLaw d) {a : ℝ} (ha' : a < rhoStarConst d) :
    ∀ᶠ J in 𝓝[>] (0 : ℝ), a < endpoint d J * (J ^ densExp d)⁻¹ := by
  have hr := Sec1.rhoStarConst_pos d
  obtain ⟨ν, hν, hν'⟩ := exists_between (lt_min (show (0:ℝ) < 1 from zero_lt_one)
    (div_pos (sub_pos.mpr ha') hr))
  obtain ⟨hν₁, hν₂⟩ := lt_min_iff.mp hν'
  have hlo : a < (1 - ν) * rhoStarConst d := by
    linarith [(lt_div_iff₀ hr).mp hν₂]
  filter_upwards [self_mem_nhdsWithin, small_affine ha hν hν₁] with J hj h
  change 0 < J at hj
  rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  exact (mul_lt_mul_of_pos_right hlo (Real.rpow_pos_of_pos hj _)).trans_le
    (le_csSup (ends_bounded d J) h.2)

lemma endpoint_upper (ht : ∀ᶠ J in 𝓝[>] (0 : ℝ), HasEnergyLimit d J)
    (ha : AffineLaw d) {b : ℝ} (hb : rhoStarConst d < b) :
    ∀ᶠ J in 𝓝[>] (0 : ℝ), endpoint d J * (J ^ densExp d)⁻¹ < b := by
  obtain ⟨t, ζ, ht', hζ, hgap⟩ := choose_comparison d hb
  have htpos := zero_lt_one.trans ht'
  have hscale : Tendsto (fun J : ℝ => t * J) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hzero : Tendsto (fun J : ℝ => J) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hzero.const_mul t
    · exact eventually_mem_nhdsWithin.mono fun _ hj => mul_pos htpos hj
  have hcoef : 0 < (kappaConst d - ζ) * t ^ costExp d - kappaConst d := by
    have hb' := (Sec1.rhoStarConst_pos d).trans hb
    have hleft := mul_pos (Sec1.exchangeDensity_pos d) (sub_pos.mpr ht')
    exact pos_of_mul_pos_left (hleft.trans hgap) hb'.le
  filter_upwards [self_mem_nhdsWithin, ht, hscale.eventually ht,
    hscale.eventually (volume_bounds d hζ), scaled_slope_bounds ht ha hζ] with
      J hj hjt htt hv hs
  have hu := rescaled_comparison hj ht' hjt htt (endpoint_greatest hjt).1 hs.2 (hv htt)
  exact lt_of_mul_lt_mul_left (hu.trans_lt hgap) hcoef.le

theorem endpoint_limit (ht : ∀ᶠ J in 𝓝[>] (0 : ℝ), HasEnergyLimit d J)
    (ha : AffineLaw d) :
    Tendsto (fun J : ℝ => endpoint d J * J ^ (-d.toReal / (d.toReal + 2)))
      (𝓝[>] 0) (𝓝 (rhoStarConst d)) := by
  have h : Tendsto (fun J : ℝ => endpoint d J * (J ^ densExp d)⁻¹)
      (𝓝[>] 0) (𝓝 (rhoStarConst d)) :=
    tendsto_order.2 ⟨fun _ h => endpoint_lower ha h, fun _ h => endpoint_upper ht ha h⟩
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with J hj
  change 0 < J at hj
  rw [neg_div, Real.rpow_neg hj.le]
  rfl

/-- Deduction of Corollary 1.2 from convergence at fixed exchange and
Theorem 1.1. The two volume bounds come from the finite-torus estimates.
No assumption about derivatives or monotonicity in exchange is needed. -/
theorem limitingLaw_of_affine (ht : ∀ᶠ J in 𝓝[>] (0 : ℝ), HasEnergyLimit d J)
    (ha : AffineLaw d) : LimitingLaw d :=
  ⟨ht.mono fun _ h => endpoint_greatest h, chemical_limit ht ha, endpoint_limit ht ha⟩

theorem limitingLaw_of_joint (hj : JointLaw d) : LimitingLaw d := by
  apply limitingLaw_of_affine
  · obtain ⟨c, hc, h⟩ := hj (1 / 2) (by norm_num) (by norm_num)
    have he : ∀ᶠ J : ℝ in 𝓝[>] 0, J < c := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc)
    filter_upwards [self_mem_nhdsWithin, he] with J hp hJ
    exact (h J hp hJ.le).1
  · intro ν hp hl
    obtain ⟨c, hc, h⟩ := hj ν hp hl
    exact ⟨c, hc, fun J hJ hj' => (h J hJ hj').2.1⟩

end WeakExchange
