-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Absorb
public import WeakExchange.BalancedLimit
import Mathlib

/-! # Uniform comparison of every supporting slope with the balanced chemical potential -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {u : Sites d L → Kind} {f : Wave d L}

open Filter Topology

lemma slope_uniform (d : Dim) {b ε : ℝ} (hb0 : 0 < b) (hb8 : b < 1/8) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ {J m : ℝ}, 0 < J → R₀ ≤ polaronR d (4 / J) →
      Supports (energy d J) (cutoff d J (8*b)) m →
        |polaronR d (4/J)^2*m - kappaConst d| ≤ ε := by
  have hν0 : 0 < 8 * b := by linarith
  have hν1 : 8 * b < 1 := by linarith
  have hz : 0 < ε * (8*b) := by positivity
  have hev : ∀ᶠ J : ℝ in 𝓝[>] 0, VolumeBounds d J (ε * (8*b)) ∧ J < 1 := by
    filter_upwards [volume_bounds d hz,
      eventually_mem_nhdsWithin.mono fun J hJ => (thermodynamic d hJ).1,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with J hvb hth hJ1
    exact ⟨hvb hth, hJ1⟩
  obtain ⟨τ, hτ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  let τ₁ : ℝ := min τ 1
  have hτ₁_pos : 0 < τ₁ := lt_min hτ zero_lt_one
  have hτc_pos : 0 < τ₁ ^ costExp d := Real.rpow_pos_of_pos hτ₁_pos _
  let R_slope : ℝ := max 1 (Real.sqrt ((τ₁ ^ costExp d)⁻¹))
  refine ⟨R_slope, le_max_left _ _, ?_⟩
  intro J m hJ hR hm
  have hR_sqrt : Real.sqrt ((τ₁ ^ costExp d)⁻¹) ≤ polaronR d (4 / J) :=
    (le_max_right _ _).trans hR
  have hsq : (τ₁ ^ costExp d)⁻¹ ≤ (J ^ costExp d)⁻¹ := by
    calc (τ₁ ^ costExp d)⁻¹
        = (Real.sqrt ((τ₁ ^ costExp d)⁻¹)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ polaronR d (4 / J) ^ 2 := pow_le_pow_left₀ (by positivity) hR_sqrt 2
      _ = (J ^ costExp d)⁻¹ := length_sq d hJ
  have hJc_pos : 0 < J ^ costExp d := Real.rpow_pos_of_pos hJ _
  have hpow_le : J ^ costExp d ≤ τ₁ ^ costExp d :=
    (inv_le_inv₀ hτc_pos hJc_pos).mp hsq
  have hJ_le_τ₁ : J ≤ τ₁ := by
    by_contra hgt
    have hlt : τ₁ < J := lt_of_not_ge hgt
    exact not_lt_of_ge hpow_le (Real.rpow_lt_rpow hτ₁_pos.le hlt (cost_pos d))
  obtain ⟨hvb, hJ1⟩ := hsub ⟨hJ, hJ_le_τ₁.trans (min_le_left _ _)⟩
  have hcut : rhoStarConst d * J ^ densExp d ≤ 1 := by
    have h1 : J ^ densExp d ≤ 1 := Real.rpow_le_one hJ.le hJ1.le (dens_pos d).le
    have h2 : rhoStarConst d ≤ 1 := (Sec1.rhoStar_lt_one d).le
    nlinarith [Sec1.rhoStarConst_pos d]
  obtain ⟨hlo,hhi⟩ := support_bounds hJ hν0 hν1 hz hcut hvb hm
  rw [← length_sq d hJ] at hlo hhi
  rw [mul_div_cancel_right₀ _ hν0.ne'] at hhi
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hν1.le hε.le]

lemma matching_slope (d : Dim) {b ε : ℝ} (hb0 : 0 < b) (hb8 : b < 1/8)
    (hε : 0 < ε) (he : ε ≤ 1) {μ : ℝ → ℝ}
    (hμ : Tendsto (fun R => R^2 * μ R) atTop (𝓝 (kappaConst d))) :
    ∀ᶠ R : ℝ in atTop, |R^2 * μ R| ≤ kappaConst d + 1 ∧
      ∀ {J m : ℝ}, 0 < J → R = polaronR d (4 / J) →
        Supports (energy d J) (cutoff d J (8*b)) m →
          |R^2*m - R^2*μ R| ≤ ε := by
  obtain ⟨R₀,_,hs⟩ := slope_uniform d hb0 hb8 (half_pos hε)
  filter_upwards [eventually_ge_atTop R₀, (Metric.tendsto_nhds.mp hμ _ (half_pos hε))]
    with R hr hm
  rw [Real.dist_eq,abs_lt] at hm
  refine ⟨abs_le.mpr (by constructor <;> linarith [Sec1.kappaConst_pos d]),?_⟩
  intro J m hJ hrJ hsup
  subst R
  have := abs_le.mp (hs hJ hr hsup)
  exact abs_le.mpr (by constructor <;> linarith)

end WeakExchange.Exterior
