-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Defs
public import HubbardSurface.Sec1Constants
public import HubbardSurface.Sec2Surface
public import HubbardSurface.CellMeas
public import HubbardFerro.Hooks

/-!
# Section 3 (Few Holes on a `BR`-Torus) and Section 7.2 (Density-Uniform Excess Lemma 7.1)

Proves:
- `proposition_3_1` (`prop:few`, Section 3): for every `d ∈ {2, 3}`, there exists `c₂ > 0`
  such that on a torus of side `2 ⌈B R⌉`, `R^2 Y_n(Λ') ≥ κ_d n + c₂ n^{1 - 1/d} - ζ n`.
- `lemma_7_1` (`lem:uniform`, Section 7.2): density-uniform excess inequality for all
  `h ≥ 1` with `h R^d / N ≤ ρ_*` and every `h`-hole state with `Y(ρ) ≤ (κ_d + 1) h R^{-2}`.
-/

@[expose] public section

noncomputable section

namespace HubbardSurface.Sec3

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface
open HubbardSurface.Sec1 HubbardSurface.Sec2 HubbardSurface.CellMeas
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-- Existence of a second chemical potential `m₁ > κ_d` with
`ψ(m₁) := m₁ - (L_{1,d} m₁^{1+d/2} - a) / (2 ρ_*) > κ_d` and `L_{1,d} m₁^{1+d/2} > a`. -/
lemma exists_second_chem_pot (d : Dim) :
    ∃ m₁ c_ψ : ℝ, kappaConst d < m₁ ∧ 0 < c_ψ ∧
      exchangeDensity d.toNat < fermiL1 d * m₁ ^ (1 + d.toReal / 2) ∧
      kappaConst d + c_ψ ≤
        m₁ - (fermiL1 d * m₁ ^ (1 + d.toReal / 2) - exchangeDensity d.toNat) /
          (2 * rhoStarConst d) := by
  have hκ_pos := kappaConst_pos d
  have hρ_pos := rhoStarConst_pos d
  have hL_pos := fermiL1_pos d
  have hd_pos := dim_toReal_pos d
  let ψ : ℝ → ℝ := fun m =>
    m - (fermiL1 d * m ^ (1 + d.toReal / 2) - exchangeDensity d.toNat) / (2 * rhoStarConst d)
  have hψ_κ : ψ (kappaConst d) = kappaConst d := by
    dsimp only [ψ]
    rw [L_one_mul_kappa_rpow_eq_a d, sub_self, zero_div, sub_zero]
  have hderiv_rpow : HasDerivAt (fun m : ℝ => m ^ (1 + d.toReal / 2))
      ((1 + d.toReal / 2) * (kappaConst d) ^ (d.toReal / 2)) (kappaConst d) := by
    have h1 := Real.hasDerivAt_rpow_const (p := 1 + d.toReal / 2) (Or.inl hκ_pos.ne')
    simpa [show (1 + d.toReal / 2) - 1 = d.toReal / 2 by ring] using h1
  have hderiv_ψ : HasDerivAt ψ (1 / 2 : ℝ) (kappaConst d) := by
    have h1 : HasDerivAt (fun m : ℝ => fermiL1 d * m ^ (1 + d.toReal / 2) - exchangeDensity d.toNat)
        (fermiL1 d * ((1 + d.toReal / 2) * (kappaConst d) ^ (d.toReal / 2))) (kappaConst d) :=
      (hderiv_rpow.const_mul (fermiL1 d)).sub_const (exchangeDensity d.toNat)
    have h2 : HasDerivAt (fun m : ℝ =>
          (fermiL1 d * m ^ (1 + d.toReal / 2) - exchangeDensity d.toNat) / (2 * rhoStarConst d))
        ((fermiL1 d * ((1 + d.toReal / 2) * (kappaConst d) ^ (d.toReal / 2))) /
          (2 * rhoStarConst d)) (kappaConst d) :=
      h1.div_const (2 * rhoStarConst d)
    have h3 := (hasDerivAt_id (kappaConst d)).sub h2
    have hval : 1 - fermiL1 d * ((1 + d.toReal / 2) * (kappaConst d) ^ (d.toReal / 2)) /
        (2 * rhoStarConst d) = 1 / 2 := by
      have hρeq := one_add_half_d_mul_L_one_eq_rhoStar d
      have hnum : fermiL1 d * ((1 + d.toReal / 2) * (kappaConst d) ^ (d.toReal / 2)) =
          rhoStarConst d := by linarith
      rw [hnum]
      field_simp [hρ_pos.ne']; ring
    rwa [hval] at h3
  have hslope : Tendsto (fun m => (m - kappaConst d)⁻¹ * (ψ m - ψ (kappaConst d)))
      (𝓝[≠] (kappaConst d)) (𝓝 (1 / 2 : ℝ)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hderiv_ψ
    exact h.congr fun m => by simp [slope_def_field, div_eq_inv_mul]
  have hslope_gt : Tendsto (fun m => (m - kappaConst d)⁻¹ * (ψ m - ψ (kappaConst d)))
      (𝓝[>] (kappaConst d)) (𝓝 (1 / 2 : ℝ)) :=
    hslope.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have hev : ∀ᶠ m in 𝓝[>] (kappaConst d), (1 / 4 : ℝ) < (m - kappaConst d)⁻¹ * (ψ m - ψ (kappaConst d)) :=
    hslope_gt.eventually (Ioi_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ m in 𝓝[>] (kappaConst d), kappaConst d < m := self_mem_nhdsWithin
  obtain ⟨m₁, hm₁_gt, hslope_m₁⟩ := (hev2.and hev).exists
  have hdiff_pos : 0 < m₁ - kappaConst d := sub_pos.mpr hm₁_gt
  have hψ_gt : kappaConst d < ψ m₁ := by
    have h1 := mul_lt_mul_of_pos_left hslope_m₁ hdiff_pos
    rw [← mul_assoc, mul_inv_cancel₀ hdiff_pos.ne', one_mul, hψ_κ] at h1
    linarith
  have hL_gt : exchangeDensity d.toNat < fermiL1 d * m₁ ^ (1 + d.toReal / 2) := by
    rw [← L_one_mul_kappa_rpow_eq_a d]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hκ_pos.le hm₁_gt (by positivity)) hL_pos
  exact ⟨m₁, ψ m₁ - kappaConst d, hm₁_gt, sub_pos.mpr hψ_gt, hL_gt, by linarith⟩

/-- Auxiliary helper: choosing cell scales `l = ⌊R^{(d+1)/(2d)}⌋₊` and `q = ⌈(l^d / R)^{1/2}⌉₊`
as `R → ∞` makes `1/l`, `1/q`, `l^2 / R^2`, `R * q / l^d`, and `l / R` all tend to `0`. -/
lemma cell_scales_tendsto (d : Dim) :
    let l_of : ℝ → ℕ := fun R => Nat.floor (R ^ ((d.toReal + 1) / (2 * d.toReal)))
    let q_of : ℝ → ℕ := fun R => Nat.ceil (Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R))
    Tendsto (fun R : ℝ => (1 : ℝ) / (l_of R : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => (1 : ℝ) / (q_of R : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => ((l_of R : ℝ) ^ 2) / R ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => (l_of R : ℝ) / R) atTop (𝓝 0) := by
  intro l_of q_of
  have hd_pos := dim_toReal_pos d
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  have hd2 : 2 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hα_pos : 0 < (d.toReal + 1) / (2 * d.toReal) := by positivity
  have hα_lt1 : (d.toReal + 1) / (2 * d.toReal) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hl_top : Tendsto (fun R : ℝ => (l_of R : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun R : ℝ => R ^ ((d.toReal + 1) / (2 * d.toReal))) atTop atTop :=
      tendsto_rpow_atTop hα_pos
    refine tendsto_atTop_mono' atTop ?_ (hpow.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
    have := Nat.lt_floor_add_one (R ^ ((d.toReal + 1) / (2 * d.toReal)))
    linarith
  have h1l : Tendsto (fun R : ℝ => (1 : ℝ) / (l_of R : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl_top
  have hlR : Tendsto (fun R : ℝ => (l_of R : ℝ) / R) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ => R ^ ((d.toReal + 1) / (2 * d.toReal) - 1)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -((d.toReal + 1) / (2 * d.toReal) - 1)) |>.congr
        fun R => by congr 1; ring
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hRpos : 0 < R := by linarith
      have hle : (l_of R : ℝ) ≤ R ^ ((d.toReal + 1) / (2 * d.toReal)) :=
        Nat.floor_le (Real.rpow_nonneg hRpos.le _)
      calc (l_of R : ℝ) / R ≤ R ^ ((d.toReal + 1) / (2 * d.toReal)) / R :=
            div_le_div_of_nonneg_right hle hRpos.le
        _ = R ^ ((d.toReal + 1) / (2 * d.toReal) - 1) := by
            rw [Real.rpow_sub hRpos, Real.rpow_one]
  have hl2R2 : Tendsto (fun R : ℝ => ((l_of R : ℝ) ^ 2) / R ^ 2) atTop (𝓝 0) := by
    have h := hlR.mul hlR
    rw [mul_zero] at h
    exact h.congr fun R => by ring
  -- `l^d / R ≥ (1/2)^d * R^{(d-1)/2} → ∞`
  have hld_div_R_top : Tendsto (fun R : ℝ => ((l_of R : ℝ) ^ d.toNat) / R) atTop atTop := by
    have hpow : Tendsto (fun R : ℝ => ((1 / 2 : ℝ) ^ d.toNat) * R ^ ((d.toReal - 1) / 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_rpow_atTop (by linarith))
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ (2 * d.toReal / (d.toReal + 1)))] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
    have hRα_ge2 : 2 ≤ R ^ ((d.toReal + 1) / (2 * d.toReal)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hR hα_pos.le
      rw [← Real.rpow_mul (by norm_num)] at h1
      have hexp : 2 * d.toReal / (d.toReal + 1) * ((d.toReal + 1) / (2 * d.toReal)) = 1 := by
        field_simp [hd_pos.ne', (show d.toReal + 1 ≠ 0 by linarith)]
      rwa [hexp, Real.rpow_one] at h1
    have hl_ge : (1 / 2 : ℝ) * R ^ ((d.toReal + 1) / (2 * d.toReal)) ≤ (l_of R : ℝ) := by
      have := Nat.lt_floor_add_one (R ^ ((d.toReal + 1) / (2 * d.toReal)))
      linarith
    have hld_ge : ((1 / 2 : ℝ) ^ d.toNat) * R ^ ((d.toReal + 1) / 2) ≤ (l_of R : ℝ) ^ d.toNat := by
      have h1 := pow_le_pow_left₀ (by positivity) hl_ge d.toNat
      rw [mul_pow, ← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hRpos.le, hnat] at h1
      have hexp : (d.toReal + 1) / (2 * d.toReal) * d.toReal = (d.toReal + 1) / 2 := by
        field_simp [hd_pos.ne']
      rwa [hexp] at h1
    calc ((1 / 2 : ℝ) ^ d.toNat) * R ^ ((d.toReal - 1) / 2)
        = (((1 / 2 : ℝ) ^ d.toNat) * R ^ ((d.toReal + 1) / 2)) / R := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hRpos.ne']
          congr 2; ring
      _ ≤ (l_of R : ℝ) ^ d.toNat / R := div_le_div_of_nonneg_right hld_ge hRpos.le
  have hsqrt_top : Tendsto (fun R : ℝ => Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b => by
      filter_upwards [Filter.tendsto_atTop.mp hld_div_R_top (max 0 b ^ 2)] with R hR
      calc b ≤ max 0 b := le_max_right _ _
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
        _ ≤ Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R) := Real.sqrt_le_sqrt hR
  have hq_top : Tendsto (fun R : ℝ => (q_of R : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_ceil _) hsqrt_top
  have h1q : Tendsto (fun R : ℝ => (1 : ℝ) / (q_of R : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq_top
  have hRq_ld : Tendsto (fun R : ℝ => R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ => 2 / Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)
    · filter_upwards [eventually_ge_atTop (1 : ℝ),
        Filter.tendsto_atTop.mp hsqrt_top 1,
        Filter.tendsto_atTop.mp hl_top 1] with R hR hsq1 hl1
      have hRpos : 0 < R := by linarith
      have hlpos : 0 < (l_of R : ℝ) := by linarith
      have hq_le : (q_of R : ℝ) ≤ 2 * Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R) := by
        have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg (((l_of R : ℝ) ^ d.toNat) / R))
        linarith
      have hsq_pos : 0 < Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R) := by linarith
      have hsq_sq : Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R) ^ 2 = ((l_of R : ℝ) ^ d.toNat) / R :=
        Real.sq_sqrt (by positivity)
      calc R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat
          ≤ R * (2 * Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R)) / (l_of R : ℝ) ^ d.toNat := by gcongr
        _ = 2 / Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R) := by
            rw [div_eq_div_iff (by positivity) hsq_pos.ne']
            have : R * (2 * Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R)) *
                Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R) =
              2 * R * (Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R) ^ 2) := by ring
            rw [this, hsq_sq]
            field_simp [hRpos.ne']
  exact ⟨h1l, h1q, hl2R2, hRq_ld, hlR⟩

set_option maxHeartbeats 600000 in
/-- **Proposition 3.1 (`prop:few`, Section 3):**
There exists `c₂ > 0` depending only on `d` such that for all `n ≥ 1`, `0 < ζ < 1`, `B₀ ≥ 1`,
there exist `B ≥ B₀` and `R₀ > 0` such that for all `U > 0` with `R := polaronR d U ≥ R₀`,
on the even torus `Λ'` of side `L' = 2 ⌈B R⌉`,
`R^2 Y_n(Λ') ≥ κ_d n + c₂ n^{1 - 1/d} - ζ n`. -/
theorem proposition_3_1 (d : Dim) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (ζ B₀ : ℝ), 0 < ζ → ζ < 1 → 1 ≤ B₀ →
        ∃ B R₀ : ℝ, B₀ ≤ B ∧ 0 < R₀ ∧
          ∀ (U : ℝ), 0 < U → R₀ ≤ polaronR d U →
            let L' : ℕ := 2 * Nat.ceil (B * polaronR d U)
            ∀ [NeZero L'],
              kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) ≤
                polaronR d U ^ 2 * torusY d L' U n := by
  have hd_pos := dim_toReal_pos d
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  have ha_pos := exchangeDensity_pos d
  have hκ_pos := kappaConst_pos d
  have hρ_pos := rhoStarConst_pos d
  have hL1_pos := fermiL1_pos d
  obtain ⟨m₁, c_ψ, hm₁_gt, hcψ_pos, hLm₁_gt, hψ_m₁⟩ := exists_second_chem_pot d
  have hm₁_pos : 0 < m₁ := hκ_pos.trans hm₁_gt
  obtain ⟨c₁, hc₁_pos, hthm23⟩ := HubbardSurface.Sec2.theorem_2_3_proved d
  obtain ⟨C_ex, hCex_pos, hdop⟩ := tJ_doping_lower_of_cell_meas d
  -- Surface constant when `v_s ≥ n / (2 ρ_*)`
  let c_surf_base : ℝ :=
    min (1 / (2 * rhoStarConst d))
      ((kappaConst d) ^ (-(1 : ℝ) / 2) * (1 / (2 * rhoStarConst d)) ^ (1 - 1 / d.toReal))
  have hc_surf_base_pos : 0 < c_surf_base :=
    lt_min (by positivity) (by positivity)
  let c_surf : ℝ := c₁ * (kappaConst d) ^ (1 + d.toReal / 2) * c_surf_base
  have hc_surf_pos : 0 < c_surf := by positivity
  let c₂ : ℝ := min 1 (min c_ψ c_surf)
  have hc₂_pos : 0 < c₂ := lt_min one_pos (lt_min hcψ_pos hc_surf_pos)
  refine ⟨c₂, hc₂_pos, fun n hn ζ B₀ hζ hζ1 hB₀ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pow_le : (n : ℝ) ^ (1 - 1 / d.toReal) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ (1 - 1 / d.toReal) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [div_pos one_pos hd_pos])
      _ = (n : ℝ) := Real.rpow_one _
  -- Choose `ζ₁ ∈ (0, 1)` small enough so all `ζ₁`-proportional errors are `≤ ζ / 4 * n`
  let K_err : ℝ :=
    1 + fermiL1 d * m₁ ^ (1 + d.toReal / 2) / (2 * rhoStarConst d) +
      4 * (kappaConst d + 2)
  have hKerr_pos : 0 < K_err := by positivity
  let ζ₁ : ℝ := min (1 / 2) (ζ / (4 * K_err))
  have hζ₁_pos : 0 < ζ₁ := lt_min (by norm_num) (by positivity)
  have hζ₁_lt1 : ζ₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hζ₁_K : ζ₁ * K_err ≤ ζ / 4 := by
    have h1 : ζ₁ ≤ ζ / (4 * K_err) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hKerr_pos.le
    have h3 : ζ / (4 * K_err) * K_err = ζ / 4 := by field_simp [hKerr_pos.ne']
    linarith only [h2, h3]
  -- Invoke Main Theorem 2.3 at `M₀ = max 1 m₁` and `ζ₁`
  obtain ⟨ε₀, C₁, Q₀, hε₀_pos, hC₁_pos, hQ₀_pos, h23⟩ :=
    hthm23 (max 1 m₁) ζ₁ (le_max_left _ _) hζ₁_pos hζ₁_lt1
  let B : ℝ := max B₀ (max 2 (C₁ / 2 + 1))
  have hB_ge_B0 : B₀ ≤ B := le_max_left _ _
  have hB_ge2 : 2 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_geC1 : C₁ / 2 + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB_pos : 0 < B := by linarith
  -- Asymptotic scale limits for `l(R)`, `q(R)`, `τ(R)`
  let l_of : ℝ → ℕ := fun R => Nat.floor (R ^ ((d.toReal + 1) / (2 * d.toReal)))
  let q_of : ℝ → ℕ := fun R => Nat.ceil (Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R))
  let τ_of : ℝ → ℝ := fun R => Real.sqrt (((l_of R : ℝ) ^ 2) / R ^ 2 + 1 / (q_of R : ℝ))
  obtain ⟨h1l, h1q, hl2R2, hRq_ld, hlR⟩ := cell_scales_tendsto d
  have hτ_tend : Tendsto τ_of atTop (𝓝 0) := by
    have hsum : Tendsto (fun R : ℝ => ((l_of R : ℝ) ^ 2) / R ^ 2 + 1 / (q_of R : ℝ)) atTop (𝓝 0) := by
      have h := hl2R2.add h1q
      rwa [add_zero] at h
    have h := (Real.continuous_sqrt.tendsto 0).comp hsum
    rwa [Real.sqrt_zero] at h
  -- Combine all large-`R` conditions via `Filter.Eventually` on `atTop`
  have hev_all : ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧
      1 / R ≤ ε₀ ∧
      1 ≤ l_of R ∧
      100 * l_of R ≤ 2 * Nat.ceil (B * R) ∧
      1 ≤ q_of R ∧
      n ≤ torusSites d (2 * Nat.ceil (B * R)) ∧
      0 < τ_of R ∧
      τ_of R < exchangeDensity d.toNat / 2 ∧
      -- Kinetic perturbation error
      2 * Real.sqrt ((kappaConst d + 2) * (n : ℝ)) *
          (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) * Real.sqrt (n : ℝ)) +
        (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) * Real.sqrt (n : ℝ)) ^ 2 ≤
        (ζ / 8) * (n : ℝ) ∧
      -- Outside-`Ω_s` hole error
      Q₀ * (2 / τ_of R) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * ((kappaConst d + 2) * (n : ℝ)) +
          C_ex * (1 / (q_of R : ℝ)) * (n : ℝ)) ≤ (ζ / 8) * (n : ℝ) ∧
      -- Exchange cell-boundary error `C_ex * (4 B)^d * (1/l + 1/q) ≤ min (ζ/8 * n) (1/2 * n)`
      C_ex * (4 * B) ^ d.toNat * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤
        min ((ζ / 8) * (n : ℝ)) ((1 / 2 : ℝ) * (n : ℝ)) ∧
      -- `τ * (4 (κ + 2) / a) * n ≤ ζ / 8 * n`
      τ_of R * (4 * (kappaConst d + 2) / exchangeDensity d.toNat) * (n : ℝ) ≤ (ζ / 8) * (n : ℝ) ∧
      -- Near-ground tolerance `1 / R ≤ min (ζ / 8 * n) (1 / 2 * n)`
      1 / R ≤ min ((ζ / 8) * (n : ℝ)) ((1 / 2 : ℝ) * (n : ℝ)) := by
    have h_R1 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
    have h_Rε : ∀ᶠ R : ℝ in atTop, 1 / R ≤ ε₀ := by
      filter_upwards [eventually_ge_atTop (1 / ε₀)] with R hR
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hR)]
      have := (div_le_iff₀ hε₀_pos).mp hR; linarith
    have h_l1 : ∀ᶠ R : ℝ in atTop, 1 ≤ l_of R := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hge1 : ((1 : ℕ) : ℝ) ≤ R ^ ((d.toReal + 1) / (2 * d.toReal)) := by
        simpa using Real.one_le_rpow hR (by positivity : (0 : ℝ) ≤ (d.toReal + 1) / (2 * d.toReal))
      exact Nat.le_floor hge1
    have h_100l : ∀ᶠ R : ℝ in atTop, 100 * l_of R ≤ 2 * Nat.ceil (B * R) := by
      filter_upwards [hlR.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * B / 100)),
        eventually_ge_atTop (1 : ℝ)] with R hRlt hR1
      have hRpos : 0 < R := by linarith
      have h1 : (100 * l_of R : ℝ) < 2 * (B * R) := by
        have := (div_lt_iff₀ hRpos).mp hRlt; linarith
      have h2 : (B * R) ≤ (Nat.ceil (B * R) : ℝ) := Nat.le_ceil _
      have h3 : ((100 * l_of R : ℕ) : ℝ) ≤ ((2 * Nat.ceil (B * R) : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h3
    have h_q1 : ∀ᶠ R : ℝ in atTop, 1 ≤ q_of R := by
      filter_upwards [h_l1, eventually_ge_atTop (1 : ℝ)] with R hl1 hR1
      have hpos : 0 < Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R) :=
        Real.sqrt_pos.mpr (div_pos (pow_pos (by exact_mod_cast hl1) _) (by linarith))
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have h_nN : ∀ᶠ R : ℝ in atTop, n ≤ torusSites d (2 * Nat.ceil (B * R)) := by
      filter_upwards [eventually_ge_atTop ((n : ℝ) + 1)] with R hR
      have hLge : n ≤ 2 * Nat.ceil (B * R) := by
        have h1 : (n : ℝ) ≤ 2 * (Nat.ceil (B * R) : ℝ) := by
          have := Nat.le_ceil (B * R); nlinarith
        exact_mod_cast h1
      calc n ≤ 2 * Nat.ceil (B * R) := hLge
        _ ≤ (2 * Nat.ceil (B * R)) ^ d.toNat := Nat.le_self_pow (by cases d <;> decide) _
    have h_τpos : ∀ᶠ R : ℝ in atTop, 0 < τ_of R := by
      filter_upwards [h_q1] with R hq1
      refine Real.sqrt_pos.mpr ?_
      have : 0 < (1 : ℝ) / (q_of R : ℝ) := div_pos one_pos (by exact_mod_cast hq1)
      have : 0 ≤ ((l_of R : ℝ) ^ 2) / R ^ 2 := by positivity
      linarith
    have h_τhalf : ∀ᶠ R : ℝ in atTop, τ_of R < exchangeDensity d.toNat / 2 :=
      hτ_tend.eventually (Iio_mem_nhds (by positivity))
    have h_kin : ∀ᶠ R : ℝ in atTop,
        2 * Real.sqrt ((kappaConst d + 2) * (n : ℝ)) *
            (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) * Real.sqrt (n : ℝ)) +
          (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) * Real.sqrt (n : ℝ)) ^ 2 ≤
          (ζ / 8) * (n : ℝ) := by
      have ht : Tendsto (fun R : ℝ =>
          2 * Real.sqrt ((kappaConst d + 2) * (n : ℝ)) *
            (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) * Real.sqrt (n : ℝ)) +
          (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) * Real.sqrt (n : ℝ)) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ => C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) * Real.sqrt (n : ℝ))
            atTop (𝓝 0) := by
          have h := (hRq_ld.const_mul C_ex).mul_const (Real.sqrt (n : ℝ))
          rwa [mul_zero, zero_mul] at h
        have h2 := (h1.const_mul (2 * Real.sqrt ((kappaConst d + 2) * (n : ℝ)))).add (h1.pow 2)
        simpa only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using h2
      exact ht.eventually (Iic_mem_nhds (by positivity))
    have h_out : ∀ᶠ R : ℝ in atTop,
        Q₀ * (2 / τ_of R) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * ((kappaConst d + 2) * (n : ℝ)) +
            C_ex * (1 / (q_of R : ℝ)) * (n : ℝ)) ≤ (ζ / 8) * (n : ℝ) := by
      have ht : Tendsto (fun R : ℝ =>
          2 * Q₀ * C_ex * ((kappaConst d + 2) * (n : ℝ) + (n : ℝ)) * τ_of R) atTop (𝓝 0) := by
        simpa using hτ_tend.const_mul (2 * Q₀ * C_ex * ((kappaConst d + 2) * (n : ℝ) + (n : ℝ)))
      filter_upwards [h_τpos, ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < (ζ / 8) * (n : ℝ)))] with R hτp hRle
      have hsq : τ_of R ^ 2 = ((l_of R : ℝ) ^ 2) / R ^ 2 + 1 / (q_of R : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hbound : C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * ((kappaConst d + 2) * (n : ℝ)) +
            C_ex * (1 / (q_of R : ℝ)) * (n : ℝ) ≤
          C_ex * ((kappaConst d + 2) * (n : ℝ) + (n : ℝ)) * τ_of R ^ 2 := by
        rw [hsq]
        have h1 : 0 ≤ C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (n : ℝ) := by positivity
        have h2 : 0 ≤ C_ex * (1 / (q_of R : ℝ)) * ((kappaConst d + 2) * (n : ℝ)) := by positivity
        linarith
      calc Q₀ * (2 / τ_of R) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * ((kappaConst d + 2) * (n : ℝ)) +
              C_ex * (1 / (q_of R : ℝ)) * (n : ℝ))
          ≤ Q₀ * (2 / τ_of R) * (C_ex * ((kappaConst d + 2) * (n : ℝ) + (n : ℝ)) * τ_of R ^ 2) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = 2 * Q₀ * C_ex * ((kappaConst d + 2) * (n : ℝ) + (n : ℝ)) * τ_of R := by
            field_simp [hτp.ne']
        _ ≤ (ζ / 8) * (n : ℝ) := hRle
    have h_ex : ∀ᶠ R : ℝ in atTop,
        C_ex * (4 * B) ^ d.toNat * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤
          min ((ζ / 8) * (n : ℝ)) ((1 / 2 : ℝ) * (n : ℝ)) := by
      have ht : Tendsto (fun R : ℝ =>
          C_ex * (4 * B) ^ d.toNat * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ))) atTop (𝓝 0) := by
        have h := (h1l.add h1q).const_mul (C_ex * (4 * B) ^ d.toNat)
        rwa [add_zero, mul_zero] at h
      exact ht.eventually (Iic_mem_nhds (lt_min (by positivity) (by positivity)))
    have h_τv : ∀ᶠ R : ℝ in atTop,
        τ_of R * (4 * (kappaConst d + 2) / exchangeDensity d.toNat) * (n : ℝ) ≤ (ζ / 8) * (n : ℝ) := by
      have ht : Tendsto (fun R : ℝ =>
          τ_of R * (4 * (kappaConst d + 2) / exchangeDensity d.toNat) * (n : ℝ)) atTop (𝓝 0) := by
        simpa using (hτ_tend.mul_const (4 * (kappaConst d + 2) / exchangeDensity d.toNat)).mul_const (n : ℝ)
      exact ht.eventually (Iic_mem_nhds (by positivity))
    have h_invR : ∀ᶠ R : ℝ in atTop,
        1 / R ≤ min ((ζ / 8) * (n : ℝ)) ((1 / 2 : ℝ) * (n : ℝ)) := by
      have ht : Tendsto (fun R : ℝ => (1 : ℝ) / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      exact ht.eventually (Iic_mem_nhds (lt_min (by positivity) (by positivity)))
    filter_upwards [h_R1, h_Rε, h_l1, h_100l, h_q1, h_nN, h_τpos, h_τhalf,
      h_kin, h_out, h_ex, h_τv, h_invR] with R h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  obtain ⟨R₀_raw, hR₀_spec⟩ := Filter.eventually_atTop.mp hev_all
  let R₀ : ℝ := max 1 R₀_raw
  refine ⟨B, R₀, hB_ge_B0, by positivity, fun U hU hRge => ?_⟩
  dsimp only
  intro _
  set R : ℝ := polaronR d U
  let L' : ℕ := 2 * Nat.ceil (B * R)
  change kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) - ζ * (n : ℝ) ≤
    R ^ 2 * torusY d L' U n
  obtain ⟨hR1, hRε, hl1, h100l, hq1, hnN, hτpos, hτhalf, hkin_err, hout_err, hex_err, hτv_err, hinvR_err⟩ :=
    hR₀_spec R ((le_max_right _ _).trans hRge)
  have hR_pos : 0 < R := by linarith
  have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hR2J : R ^ 2 * exchangeJ U = R ^ (-d.toReal) := by
    have hRpow : R ^ (-(d.toReal + 2)) = exchangeJ U := by
      dsimp only [R]; unfold polaronR
      rw [← Real.rpow_mul hJ_pos.le]
      have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
        field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_one]
    rw [← hRpow, ← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos]
    congr 1; push_cast; ring
  -- Trivial case: `R^2 Y_n(Λ') ≥ (κ_d + 1) n`
  by_cases hbig : (kappaConst d + 1) * (n : ℝ) ≤ R ^ 2 * torusY d L' U n
  · have hc₂_le1 : c₂ ≤ 1 := min_le_left _ _
    have h1 : c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) ≤ 1 * (n : ℝ) :=
      mul_le_mul hc₂_le1 hn_pow_le (Real.rpow_nonneg hn_pos.le _) zero_le_one
    have h2 : 0 ≤ ζ * (n : ℝ) := by positivity
    linarith only [hbig, h1, h2]
  push Not at hbig
  -- Take a pure near-ground state `ρ` with `R^2 Y(ρ) ≤ R^2 Y_n(Λ') + 1 / R ≤ (κ_d + 2) n`
  have hδ_pos : 0 < 1 / (R ^ 3) := by positivity
  obtain ⟨ρ, hρpos, hρtr, hρsupp, hYρ_le⟩ :=
    exists_near_ground_pure d L' n U (1 / R ^ 3) hnN hδ_pos
  have hR2_Yρ_le_Y : R ^ 2 * stateDopingY d L' U n ρ ≤ R ^ 2 * torusY d L' U n + 1 / R := by
    have h1 := mul_le_mul_of_nonneg_left hYρ_le (sq_nonneg R)
    have h2 : R ^ 2 * (torusY d L' U n + 1 / R ^ 3) = R ^ 2 * torusY d L' U n + 1 / R := by
      field_simp [hR_pos.ne']
    linarith only [h1, h2]
  have hR2_Yρ_le_big : R ^ 2 * stateDopingY d L' U n ρ ≤ (kappaConst d + 2) * (n : ℝ) := by
    have h1 : 1 / R ≤ (1 / 2 : ℝ) * (n : ℝ) := hinvR_err.trans (min_le_right _ _)
    linarith only [hR2_Yρ_le_Y, hbig, h1, hn_pos]
  -- Even torus condition `IsEvenTorusSize L'`
  have hL'_even : IsEvenTorusSize L' := by
    refine ⟨?_, ⟨Nat.ceil (B * R), by dsimp only [L']; omega⟩⟩
    have hceil : 2 ≤ Nat.ceil (B * R) := by
      have : (2 : ℝ) ≤ B * R := by nlinarith
      exact_mod_cast this.trans (Nat.le_ceil _)
    dsimp only [L']; omega
  have hK_le_Y : stateExpect (torusKOp d L' n) ρ ≤ stateDopingY d L' U n ρ :=
    stateExpect_torusKOp_le_stateDopingY d L' n U hL'_even hU ρ hρpos hρtr
      (hρsupp.trans inf_le_left)
  have hR2k_le : R ^ 2 * stateExpect (torusKOp d L' n) ρ ≤ (kappaConst d + 2) * (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hK_le_Y (sq_nonneg R)).trans hR2_Yρ_le_big
  -- Volume bound `N R^{-d} ≤ (4 B)^d`
  have hL'_le : (L' : ℝ) ≤ 4 * B * R := by
    dsimp only [L']
    have h1 : (Nat.ceil (B * R) : ℝ) < B * R + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    nlinarith only [h1, hB_ge2, hR1]
  have hNRd_le : (torusSites d L' : ℝ) * R ^ (-d.toReal) ≤ (4 * B) ^ d.toNat := by
    have hN : (torusSites d L' : ℝ) = (L' : ℝ) ^ d.toNat := by unfold torusSites; push_cast; rfl
    rw [hN]
    have h1 : (L' : ℝ) ^ d.toNat ≤ (4 * B * R) ^ d.toNat :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hL'_le _
    calc (L' : ℝ) ^ d.toNat * R ^ (-d.toReal)
        ≤ (4 * B * R) ^ d.toNat * R ^ (-d.toReal) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (4 * B) ^ d.toNat * (R ^ d.toReal * R ^ (-d.toReal)) := by
          rw [mul_pow, ← Real.rpow_natCast R, hnat]; ring
      _ = (4 * B) ^ d.toNat := by rw [← Real.rpow_add hR_pos]; simp
  -- Apply Hook E1 (`tJ_doping_lower_of_cell_meas`)
  obtain ⟨hK0, M, w, ρs, Ωs, hw0, hw1, hρs, _, _, hkin_meas, hp0, hpout_meas, hdop_meas⟩ :=
    hdop L' (l_of R) (q_of R) n U (τ_of R) ρ hL'_even hU hl1 h100l hq1 hn hnN
      hτpos (by linarith only [hτhalf, ha_pos]) hρpos hρtr hρsupp
  -- Define `v_s = R^{-d} |Ω_s|` and average `Ev = ∑ w_s v_s`
  let vs : Fin M → ℝ := fun s => R ^ (-d.toReal) * ((Ωs s).card : ℝ)
  let Ev : ℝ := ∑ s : Fin M, w s * vs s
  have hvs_nn : ∀ s, 0 ≤ vs s := fun s => mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hEv_nn : 0 ≤ Ev := Finset.sum_nonneg fun s _ => mul_nonneg (hw0 s) (hvs_nn s)
  -- Bound `R^2 Y(ρ)` from below in terms of `R^2 k + (a - τ) Ev - C_ex (4 B)^d (1/l + 1/q)`
  have hR2_dop : R ^ 2 * stateExpect (torusKOp d L' n) ρ +
      (exchangeDensity d.toNat - τ_of R) * Ev -
      C_ex * (4 * B) ^ d.toNat * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤
      R ^ 2 * stateDopingY d L' U n ρ := by
    have hmul := mul_le_mul_of_nonneg_left hdop_meas (sq_nonneg R)
    have hlhs : R ^ 2 * (stateExpect (torusKOp d L' n) ρ +
        exchangeJ U * ((exchangeDensity d.toNat - τ_of R) * ∑ s, w s * ((Ωs s).card : ℝ) -
          C_ex * (torusSites d L' : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)))) =
        R ^ 2 * stateExpect (torusKOp d L' n) ρ +
        (exchangeDensity d.toNat - τ_of R) * Ev -
        C_ex * ((torusSites d L' : ℝ) * R ^ (-d.toReal)) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) := by
      have hEv_eq : R ^ (-d.toReal) * ∑ s, w s * ((Ωs s).card : ℝ) = Ev := by
        dsimp only [Ev, vs]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      calc _ = R ^ 2 * stateExpect (torusKOp d L' n) ρ +
            (R ^ 2 * exchangeJ U) * ((exchangeDensity d.toNat - τ_of R) * ∑ s, w s * ((Ωs s).card : ℝ) -
              C_ex * (torusSites d L' : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ))) := by ring
        _ = R ^ 2 * stateExpect (torusKOp d L' n) ρ +
            (exchangeDensity d.toNat - τ_of R) * (R ^ (-d.toReal) * ∑ s, w s * ((Ωs s).card : ℝ)) -
            C_ex * ((torusSites d L' : ℝ) * R ^ (-d.toReal)) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) := by
            rw [hR2J]; ring
        _ = _ := by rw [hEv_eq]
    have herr_le : C_ex * ((torusSites d L' : ℝ) * R ^ (-d.toReal)) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤
        C_ex * (4 * B) ^ d.toNat * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) := by gcongr
    linarith only [hmul, hlhs, herr_le]
  -- Bound `Ev ≤ 4 (κ_d + 2) / a * n`
  have hEv_le : Ev ≤ (4 * (kappaConst d + 2) / exchangeDensity d.toNat) * (n : ℝ) := by
    have h1 : (exchangeDensity d.toNat / 2) * Ev ≤ (exchangeDensity d.toNat - τ_of R) * Ev :=
      mul_le_mul_of_nonneg_right (by linarith only [hτhalf]) hEv_nn
    have h2 : 0 ≤ R ^ 2 * stateExpect (torusKOp d L' n) ρ := mul_nonneg (sq_nonneg R) hK0
    have h3 : C_ex * (4 * B) ^ d.toNat * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤ (1 / 2 : ℝ) * (n : ℝ) :=
      hex_err.trans (min_le_right _ _)
    have h4 : (exchangeDensity d.toNat / 2) * Ev ≤ 2 * (kappaConst d + 2) * (n : ℝ) := by
      have hκn : (1 / 2 : ℝ) * (n : ℝ) ≤ (kappaConst d + 2) * (n : ℝ) := by nlinarith only [hκ_pos, hn_pos]
      linarith only [h1, h2, h3, hR2_dop, hR2_Yρ_le_big, hκn]
    rw [show (4 * (kappaConst d + 2) / exchangeDensity d.toNat) * (n : ℝ) =
        (2 * (kappaConst d + 2) * (n : ℝ)) / (exchangeDensity d.toNat / 2) by
          field_simp [ha_pos.ne']; ring]
    exact (le_div_iff₀' (by positivity)).mpr h4
  -- Kinetic average bound: `R^2 ∑ w_s ⟨K⟩_s ≤ R^2 k + (ζ / 8) n`
  have hR2_kin_avg : R ^ 2 * ∑ s, w s * stateExpect (torusKOp d L' n) (ρs s) ≤
      R ^ 2 * stateExpect (torusKOp d L' n) ρ + (ζ / 8) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hkin_meas (sq_nonneg R)
    set δk : ℝ := C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) * Real.sqrt (n : ℝ)
    have hδk_nn : 0 ≤ δk := by positivity
    have hsq_eq : R ^ 2 * (Real.sqrt (stateExpect (torusKOp d L' n) ρ) +
          C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat * Real.sqrt (n : ℝ)) ^ 2 =
        (Real.sqrt (R ^ 2 * stateExpect (torusKOp d L' n) ρ) + δk) ^ 2 := by
      have h1 : R * Real.sqrt (stateExpect (torusKOp d L' n) ρ) =
          Real.sqrt (R ^ 2 * stateExpect (torusKOp d L' n) ρ) := by
        rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le]
      have h2 : R * (C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat * Real.sqrt (n : ℝ)) = δk := by
        dsimp only [δk]; ring
      calc _ = (R * (Real.sqrt (stateExpect (torusKOp d L' n) ρ) +
              C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat * Real.sqrt (n : ℝ))) ^ 2 := by ring
        _ = (R * Real.sqrt (stateExpect (torusKOp d L' n) ρ) +
              R * (C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat * Real.sqrt (n : ℝ))) ^ 2 := by ring
        _ = _ := by rw [h1, h2]
    rw [hsq_eq] at hmul
    have hexpand : (Real.sqrt (R ^ 2 * stateExpect (torusKOp d L' n) ρ) + δk) ^ 2 =
        R ^ 2 * stateExpect (torusKOp d L' n) ρ +
          2 * Real.sqrt (R ^ 2 * stateExpect (torusKOp d L' n) ρ) * δk + δk ^ 2 := by
      have hsq := Real.sq_sqrt (mul_nonneg (sq_nonneg R) hK0)
      nlinarith only [hsq]
    have hsqrt_le : Real.sqrt (R ^ 2 * stateExpect (torusKOp d L' n) ρ) ≤
        Real.sqrt ((kappaConst d + 2) * (n : ℝ)) := Real.sqrt_le_sqrt hR2k_le
    have hcross : 2 * Real.sqrt (R ^ 2 * stateExpect (torusKOp d L' n) ρ) * δk ≤
        2 * Real.sqrt ((kappaConst d + 2) * (n : ℝ)) * δk := by gcongr
    linarith only [hmul, hexpand, hcross, hkin_err]
  -- Outside-hole average bound: `Q₀ ∑ w_s ∑_{x ∉ Ω_s} ⟨p_x⟩_s ≤ (ζ / 8) n`
  have hQ0_out_avg : Q₀ * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
      (ζ / 8) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpout_meas hQ₀_pos.le
    have h1 : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L' n) ρ ≤
        C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * ((kappaConst d + 2) * (n : ℝ)) := by
      have hrew : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L' n) ρ =
          C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (R ^ 2 * stateExpect (torusKOp d L' n) ρ) := by
        field_simp [hR_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hR2k_le (by positivity)
    have h2 : C_ex / (q_of R : ℝ) * (n : ℝ) = C_ex * (1 / (q_of R : ℝ)) * (n : ℝ) := by ring
    have h3 : Q₀ * ((2 / τ_of R) * (C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L' n) ρ +
          C_ex / (q_of R : ℝ) * (n : ℝ))) ≤
        Q₀ * (2 / τ_of R) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * ((kappaConst d + 2) * (n : ℝ)) +
          C_ex * (1 / (q_of R : ℝ)) * (n : ℝ)) := by
      have hsum_le : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L' n) ρ + C_ex / (q_of R : ℝ) * (n : ℝ) ≤
          C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * ((kappaConst d + 2) * (n : ℝ)) +
            C_ex * (1 / (q_of R : ℝ)) * (n : ℝ) := by linarith only [h1, h2]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    linarith only [hmul, h3, hout_err]
  -- Step 3: per-reading bound on `T_s = R^2 ⟨K⟩_s + Q₀ ∑_{x ∉ Ω_s} ⟨p_x⟩_s + a v_s` via Theorem 2.3!
  have hL'_ge_C1 : C₁ / (1 / R) ≤ (L' : ℝ) := by
    rw [one_div, div_inv_eq_mul]
    dsimp only [L']
    have h1 : B * R ≤ (Nat.ceil (B * R) : ℝ) := Nat.le_ceil _
    push_cast
    nlinarith only [h1, hB_geC1, hR_pos]
  have hper_s : ∀ s : Fin M,
      kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) -
        ζ₁ * (1 + fermiL1 d * m₁ ^ (1 + d.toReal / 2) / (2 * rhoStarConst d)) * (n : ℝ) -
        ζ₁ * exchangeDensity d.toNat * vs s ≤
      R ^ 2 * stateExpect (torusKOp d L' n) (ρs s) +
        Q₀ * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) +
        exchangeDensity d.toNat * vs s := by
    intro s
    -- Helper: scaled Theorem 2.3 at `μ = m R^{-2}` for any `0 < m ≤ max 1 m₁`
    have h23_m : ∀ m : ℝ, 0 < m → m ≤ max 1 m₁ →
        (m - ζ₁) * (n : ℝ) -
          (1 + ζ₁) * fermiL1 d * m ^ (1 + d.toReal / 2) * vs s +
          c₁ * m ^ (1 + d.toReal / 2) * min (vs s) (m ^ (-(1 : ℝ) / 2) * (vs s) ^ (1 - 1 / d.toReal)) ≤
        R ^ 2 * stateExpect (torusKOp d L' n) (ρs s) +
          Q₀ * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) := fun m hm hmle => by
      have hμ_pos : 0 < m * (1 / R) ^ 2 := by positivity
      have hμ_le : m * (1 / R) ^ 2 ≤ max 1 m₁ * (1 / R) ^ 2 := by gcongr
      have hraw := h23 (1 / R) (m * (1 / R) ^ 2) L' n (Ωs s) (ρs s)
        (by positivity) hRε hL'_ge_C1 hμ_pos hμ_le hn hnN
        (hρs s).1 (hρs s).2.1 (hρs s).2.2
      have hmul := mul_le_mul_of_nonneg_left hraw (sq_nonneg R)
      have hR2_μ_pow : R ^ 2 * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2) =
          m ^ (1 + d.toReal / 2) * R ^ (-d.toReal) := by
        rw [Real.mul_rpow hm.le (by positivity), one_div, inv_pow,
          Real.inv_rpow (sq_nonneg R), ← Real.rpow_neg (sq_nonneg R), ← Real.rpow_natCast R 2,
          ← Real.rpow_mul hR_pos.le]
        have he1 : (2 : ℕ) * -(1 + d.toReal / 2) = -(2 + d.toReal) := by push_cast; ring
        rw [he1]
        calc _ = m ^ (1 + d.toReal / 2) * (R ^ (2 : ℝ) * R ^ (-(2 + d.toReal))) := by
              push_cast; ring
          _ = m ^ (1 + d.toReal / 2) * R ^ (-d.toReal) := by
              rw [← Real.rpow_add hR_pos]; congr 2; ring
      have hR2_phi : R ^ (-d.toReal) * surfacePhi d (m * (1 / R) ^ 2) ((Ωs s).card : ℝ) =
          min (vs s) (m ^ (-(1 : ℝ) / 2) * (vs s) ^ (1 - 1 / d.toReal)) := by
        unfold surfacePhi
        rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hR_pos.le _)]
        congr 1
        dsimp only [vs]
        rw [Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) (Nat.cast_nonneg _),
          ← Real.rpow_mul hR_pos.le,
          Real.mul_rpow hm.le (by positivity), one_div, inv_pow,
          Real.inv_rpow (sq_nonneg R), ← Real.rpow_neg (sq_nonneg R),
          ← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]
        have he1 : (2 : ℕ) * -(-(1 : ℝ) / 2) = 1 := by push_cast; ring
        rw [he1, Real.rpow_one]
        have he2 : -d.toReal + 1 = -d.toReal * (1 - 1 / d.toReal) := by
          field_simp [hd_pos.ne']; ring
        calc R ^ (-d.toReal) * (m ^ (-(1 : ℝ) / 2) * R * ((Ωs s).card : ℝ) ^ (1 - 1 / d.toReal))
            = m ^ (-(1 : ℝ) / 2) * (R ^ (-d.toReal) * R ^ (1 : ℝ)) *
                ((Ωs s).card : ℝ) ^ (1 - 1 / d.toReal) := by rw [Real.rpow_one]; ring
          _ = m ^ (-(1 : ℝ) / 2) * (R ^ (-d.toReal * (1 - 1 / d.toReal)) *
                ((Ωs s).card : ℝ) ^ (1 - 1 / d.toReal)) := by
              rw [← Real.rpow_add hR_pos, he2]; ring
      have hlhs_eq :
          R ^ 2 * ((m * (1 / R) ^ 2 - ζ₁ * (1 / R) ^ 2) * (n : ℝ) -
            (1 + ζ₁) * fermiL1 d * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ) +
            c₁ * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2) * surfacePhi d (m * (1 / R) ^ 2) ((Ωs s).card : ℝ)) =
          (m - ζ₁) * (n : ℝ) -
            (1 + ζ₁) * fermiL1 d * m ^ (1 + d.toReal / 2) * vs s +
            c₁ * m ^ (1 + d.toReal / 2) * min (vs s) (m ^ (-(1 : ℝ) / 2) * (vs s) ^ (1 - 1 / d.toReal)) := by
        have h1 : R ^ 2 * ((m * (1 / R) ^ 2 - ζ₁ * (1 / R) ^ 2) * (n : ℝ)) = (m - ζ₁) * (n : ℝ) := by
          field_simp [hR_pos.ne']
        have h2 : R ^ 2 * ((1 + ζ₁) * fermiL1 d * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ)) =
            (1 + ζ₁) * fermiL1 d * m ^ (1 + d.toReal / 2) * vs s := by
          calc _ = (1 + ζ₁) * fermiL1 d * (R ^ 2 * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2)) * ((Ωs s).card : ℝ) := by ring
            _ = _ := by rw [hR2_μ_pow]; dsimp only [vs]; ring
        have h3 : R ^ 2 * (c₁ * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2) * surfacePhi d (m * (1 / R) ^ 2) ((Ωs s).card : ℝ)) =
            c₁ * m ^ (1 + d.toReal / 2) * min (vs s) (m ^ (-(1 : ℝ) / 2) * (vs s) ^ (1 - 1 / d.toReal)) := by
          calc _ = c₁ * (R ^ 2 * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2)) *
                surfacePhi d (m * (1 / R) ^ 2) ((Ωs s).card : ℝ) := by ring
            _ = c₁ * m ^ (1 + d.toReal / 2) *
                (R ^ (-d.toReal) * surfacePhi d (m * (1 / R) ^ 2) ((Ωs s).card : ℝ)) := by
                rw [hR2_μ_pow]; ring
            _ = _ := by rw [hR2_phi]
        linarith only [h1, h2, h3,
          show R ^ 2 * ((m * (1 / R) ^ 2 - ζ₁ * (1 / R) ^ 2) * (n : ℝ) -
            (1 + ζ₁) * fermiL1 d * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ) +
            c₁ * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2) * surfacePhi d (m * (1 / R) ^ 2) ((Ωs s).card : ℝ)) =
            R ^ 2 * ((m * (1 / R) ^ 2 - ζ₁ * (1 / R) ^ 2) * (n : ℝ)) -
            R ^ 2 * ((1 + ζ₁) * fermiL1 d * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ)) +
            R ^ 2 * (c₁ * (m * (1 / R) ^ 2) ^ (1 + d.toReal / 2) * surfacePhi d (m * (1 / R) ^ 2) ((Ωs s).card : ℝ)) by ring]
      have hrhs_eq : R ^ 2 * (stateExpect (torusKOp d L' n) (ρs s) +
            Q₀ * (1 / R) ^ 2 * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s)) =
          R ^ 2 * stateExpect (torusKOp d L' n) (ρs s) +
            Q₀ * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) := by
        field_simp [hR_pos.ne']
      linarith only [hmul, hlhs_eq, hrhs_eq]
    -- Case split on `v_s ≤ n / (2 ρ_*)` vs `v_s ≥ n / (2 ρ_*)`!
    by_cases hv : vs s ≤ (n : ℝ) / (2 * rhoStarConst d)
    · have hstep := h23_m m₁ hm₁_pos (le_max_right _ _)
      have hsurf_nn : 0 ≤ c₁ * m₁ ^ (1 + d.toReal / 2) *
          min (vs s) (m₁ ^ (-(1 : ℝ) / 2) * (vs s) ^ (1 - 1 / d.toReal)) :=
        mul_nonneg (by positivity) (le_min (hvs_nn s) (by positivity))
      have hcoef_pos : 0 ≤ (1 + ζ₁) * fermiL1 d * m₁ ^ (1 + d.toReal / 2) - exchangeDensity d.toNat := by
        have : 0 ≤ ζ₁ * fermiL1 d * m₁ ^ (1 + d.toReal / 2) := by positivity
        linarith only [hLm₁_gt, this]
      have hv_bd := mul_le_mul_of_nonneg_left hv hcoef_pos
      have hψ_mul := mul_le_mul_of_nonneg_right hψ_m₁ hn_pos.le
      have hc₂_le_cψ : c₂ ≤ c_ψ := (min_le_right _ _).trans (min_le_left _ _)
      have hc₂_n : c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) ≤ c_ψ * (n : ℝ) :=
        mul_le_mul hc₂_le_cψ hn_pow_le (Real.rpow_nonneg hn_pos.le _) hcψ_pos.le
      have hζv_nn : 0 ≤ ζ₁ * exchangeDensity d.toNat * vs s :=
        mul_nonneg (mul_nonneg hζ₁_pos.le ha_pos.le) (hvs_nn s)
      have h_alg :
          (m₁ - ζ₁) * (n : ℝ) -
            ((1 + ζ₁) * fermiL1 d * m₁ ^ (1 + d.toReal / 2) - exchangeDensity d.toNat) *
              ((n : ℝ) / (2 * rhoStarConst d)) =
          (m₁ - (fermiL1 d * m₁ ^ (1 + d.toReal / 2) - exchangeDensity d.toNat) /
              (2 * rhoStarConst d)) * (n : ℝ) -
            ζ₁ * (1 + fermiL1 d * m₁ ^ (1 + d.toReal / 2) / (2 * rhoStarConst d)) * (n : ℝ) := by
        field_simp [hρ_pos.ne']; ring
      linarith only [hstep, hsurf_nn, hv_bd, hψ_mul, hc₂_n, hζv_nn, h_alg]
    · push Not at hv
      have hstep := h23_m (kappaConst d) hκ_pos ((le_of_lt hm₁_gt).trans (le_max_right _ _))
      have hcancel : fermiL1 d * (kappaConst d) ^ (1 + d.toReal / 2) = exchangeDensity d.toNat :=
        L_one_mul_kappa_rpow_eq_a d
      have hmin_ge : c_surf_base * (n : ℝ) ^ (1 - 1 / d.toReal) ≤
          min (vs s) ((kappaConst d) ^ (-(1 : ℝ) / 2) * (vs s) ^ (1 - 1 / d.toReal)) := by
        refine le_min ?_ ?_
        · calc c_surf_base * (n : ℝ) ^ (1 - 1 / d.toReal)
              ≤ (1 / (2 * rhoStarConst d)) * (n : ℝ) :=
                mul_le_mul (min_le_left _ _) hn_pow_le (Real.rpow_nonneg hn_pos.le _) (by positivity)
            _ = (n : ℝ) / (2 * rhoStarConst d) := by ring
            _ ≤ vs s := hv.le
        · have hpow_v : ((n : ℝ) / (2 * rhoStarConst d)) ^ (1 - 1 / d.toReal) ≤
              (vs s) ^ (1 - 1 / d.toReal) :=
            Real.rpow_le_rpow (by positivity) hv.le (by cases d <;> norm_num [Dim.toReal])
          have hsplit : ((n : ℝ) / (2 * rhoStarConst d)) ^ (1 - 1 / d.toReal) =
              (1 / (2 * rhoStarConst d)) ^ (1 - 1 / d.toReal) * (n : ℝ) ^ (1 - 1 / d.toReal) := by
            rw [show (n : ℝ) / (2 * rhoStarConst d) = (1 / (2 * rhoStarConst d)) * (n : ℝ) by ring,
              Real.mul_rpow (by positivity) hn_pos.le]
          calc c_surf_base * (n : ℝ) ^ (1 - 1 / d.toReal)
              ≤ ((kappaConst d) ^ (-(1 : ℝ) / 2) * (1 / (2 * rhoStarConst d)) ^ (1 - 1 / d.toReal)) *
                  (n : ℝ) ^ (1 - 1 / d.toReal) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn_pos.le _)
            _ = (kappaConst d) ^ (-(1 : ℝ) / 2) * ((n : ℝ) / (2 * rhoStarConst d)) ^ (1 - 1 / d.toReal) := by
                rw [hsplit]; ring
            _ ≤ (kappaConst d) ^ (-(1 : ℝ) / 2) * (vs s) ^ (1 - 1 / d.toReal) :=
                mul_le_mul_of_nonneg_left hpow_v (by positivity)
      have hsurf_ge : c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) ≤
          c₁ * (kappaConst d) ^ (1 + d.toReal / 2) *
            min (vs s) ((kappaConst d) ^ (-(1 : ℝ) / 2) * (vs s) ^ (1 - 1 / d.toReal)) := by
        have hc₂_le_surf : c₂ ≤ c_surf := (min_le_right _ _).trans (min_le_right _ _)
        calc c₂ * (n : ℝ) ^ (1 - 1 / d.toReal)
            ≤ c_surf * (n : ℝ) ^ (1 - 1 / d.toReal) :=
              mul_le_mul_of_nonneg_right hc₂_le_surf (Real.rpow_nonneg hn_pos.le _)
          _ = c₁ * (kappaConst d) ^ (1 + d.toReal / 2) * (c_surf_base * (n : ℝ) ^ (1 - 1 / d.toReal)) := by
              dsimp only [c_surf]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmin_ge (by positivity)
      have hvol_eq : (1 + ζ₁) * fermiL1 d * (kappaConst d) ^ (1 + d.toReal / 2) * vs s =
          exchangeDensity d.toNat * vs s + ζ₁ * exchangeDensity d.toNat * vs s := by
        calc _ = (1 + ζ₁) * (fermiL1 d * (kappaConst d) ^ (1 + d.toReal / 2)) * vs s := by ring
          _ = (1 + ζ₁) * exchangeDensity d.toNat * vs s := by rw [hcancel]
          _ = _ := by ring
      have hζ_extra : 0 ≤ ζ₁ * (fermiL1 d * m₁ ^ (1 + d.toReal / 2) / (2 * rhoStarConst d)) * (n : ℝ) := by
        positivity
      linarith only [hstep, hsurf_ge, hvol_eq, hζ_extra]
  -- Step 4: Average `hper_s` over `w s`!
  have havg :
      kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) -
        ζ₁ * (1 + fermiL1 d * m₁ ^ (1 + d.toReal / 2) / (2 * rhoStarConst d)) * (n : ℝ) -
        ζ₁ * exchangeDensity d.toNat * Ev ≤
      R ^ 2 * ∑ s, w s * stateExpect (torusKOp d L' n) (ρs s) +
        Q₀ * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) +
        exchangeDensity d.toNat * Ev := by
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hper_s s) (hw0 s)
    have hlhs :
        ∑ s : Fin M, w s * (kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) -
          ζ₁ * (1 + fermiL1 d * m₁ ^ (1 + d.toReal / 2) / (2 * rhoStarConst d)) * (n : ℝ) -
          ζ₁ * exchangeDensity d.toNat * vs s) =
        kappaConst d * (n : ℝ) + c₂ * (n : ℝ) ^ (1 - 1 / d.toReal) -
          ζ₁ * (1 + fermiL1 d * m₁ ^ (1 + d.toReal / 2) / (2 * rhoStarConst d)) * (n : ℝ) -
          ζ₁ * exchangeDensity d.toNat * Ev := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      congr 1
      dsimp only [Ev]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hrhs :
        ∑ s : Fin M, w s * (R ^ 2 * stateExpect (torusKOp d L' n) (ρs s) +
          Q₀ * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) +
          exchangeDensity d.toNat * vs s) =
        R ^ 2 * ∑ s, w s * stateExpect (torusKOp d L' n) (ρs s) +
          Q₀ * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) +
          exchangeDensity d.toNat * Ev := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      · dsimp only [Ev]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    linarith only [hsum, hlhs, hrhs]
  -- Combine all error bounds!
  have hζ₁_tot :
      ζ₁ * (1 + fermiL1 d * m₁ ^ (1 + d.toReal / 2) / (2 * rhoStarConst d)) * (n : ℝ) +
        ζ₁ * exchangeDensity d.toNat * Ev ≤ (ζ / 4) * (n : ℝ) := by
    have h1 : ζ₁ * exchangeDensity d.toNat * Ev ≤
        ζ₁ * (4 * (kappaConst d + 2)) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hEv_le (mul_nonneg hζ₁_pos.le ha_pos.le)
      have hsimp : ζ₁ * exchangeDensity d.toNat *
          ((4 * (kappaConst d + 2) / exchangeDensity d.toNat) * (n : ℝ)) =
          ζ₁ * (4 * (kappaConst d + 2)) * (n : ℝ) := by
        field_simp [ha_pos.ne']
      linarith only [hmul, hsimp]
    have h2 : ζ₁ * (1 + fermiL1 d * m₁ ^ (1 + d.toReal / 2) / (2 * rhoStarConst d)) * (n : ℝ) +
        ζ₁ * (4 * (kappaConst d + 2)) * (n : ℝ) = (ζ₁ * K_err) * (n : ℝ) := by
      dsimp only [K_err]; ring
    have h3 : (ζ₁ * K_err) * (n : ℝ) ≤ (ζ / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hζ₁_K hn_pos.le
    linarith only [h1, h2, h3]
  have hτ_Ev : τ_of R * Ev ≤ (ζ / 8) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hEv_le hτpos.le
    rw [← mul_assoc] at h1
    exact h1.trans hτv_err
  have hex_le : C_ex * (4 * B) ^ d.toNat * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤ (ζ / 8) * (n : ℝ) :=
    hex_err.trans (min_le_left _ _)
  have hinvR_le : 1 / R ≤ (ζ / 8) * (n : ℝ) := hinvR_err.trans (min_le_left _ _)
  have hsplit_a : (exchangeDensity d.toNat - τ_of R) * Ev =
      exchangeDensity d.toNat * Ev - τ_of R * Ev := by ring
  have hζn : 0 ≤ ζ * (n : ℝ) := by positivity
  linarith only [havg, hR2_kin_avg, hQ0_out_avg, hR2_dop, hsplit_a, hR2_Yρ_le_Y, hζ₁_tot, hτ_Ev, hex_le, hinvR_le, hζn]

set_option maxHeartbeats 600000 in
/-- **Lemma 7.1 (`lem:uniform`, Section 7.2):**
Density-uniform excess inequality for all `h ≥ 1` with `h R^d / N ≤ ρ_*` and every `h`-hole
state `ρ` with `Y(ρ) ≤ (κ_d + 1) h R^{-2}`, exposing the cell-measurement ensemble `(w_s, ρ_s, Ω_s)`
and Hook D-1(b)'s `(s₀, center, side, η, pw, χ, Γ)` for every `s`, with threshold `R_ξ` depending
only on `(d, ξ, ℓ', η_max, μ_max)` and NOT on `h`, `N`, or `ρ`. -/
theorem lemma_7_1 (d : Dim) (ξ ℓ' : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hℓ' : 0 < ℓ') :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (η_max : ℝ), 0 < η_max →
        ∀ (μ_max : ℝ → ℝ), (∀ r : ℝ, 0 < r → 0 < μ_max r) →
          ∃ η_scale R_ξ C_box : ℝ,
            0 < η_scale ∧ η_scale ≤ η_max ∧
            0 < R_ξ ∧ kappaConst d / R_ξ ^ 2 ≤ μ_max η_scale ∧
            0 < C_box ∧
            ∀ (L h : ℕ) [NeZero L] (U : ℝ)
              (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
              IsEvenTorusSize L → 0 < U →
              R_ξ ≤ polaronR d U → R_ξ * polaronR d U ≤ (L : ℝ) →
              1 ≤ h → (h : ℝ) * polaronR d U ^ d.toReal / (torusSites d L : ℝ) ≤ rhoStarConst d →
              ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
              LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
                electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
              stateDopingY d L U h ρ ≤ (kappaConst d + 1) * (h : ℝ) * polaronR d U ^ (-2 : ℤ) →
              ∃ (M : ℕ) (w : Fin M → ℝ)
                (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
                (Ωs : Fin M → Finset (Site d.toNat L))
                (s₀ : Fin M → ℕ)
                (nW : Fin M → ℕ)
                (center : ∀ s : Fin M, Fin (nW s) → Site d.toNat L)
                (side : ∀ s : Fin M, Fin (nW s) → ℝ)
                (η : ∀ s : Fin M, Fin (nW s) → Site d.toNat L → ℝ)
                (mL : Fin M → ℕ)
                (pw : ∀ s : Fin M, Fin (mL s) → ℝ)
                (χ : ∀ s : Fin M, Fin (mL s) → Fin (nW s) → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
                (Γ : ∀ s : Fin M, Fin (mL s) → (i : Fin (nW s)) →
                  let Qi := windowBox d L (1 / (1 / polaronR d U)) (side s i * (1 / polaronR d U)) (center s i)
                  let Ωzi := liftTorusBox d L (center s i) (Ωs s ∩ Qi)
                  Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
                let μ := kappaConst d * (1 / polaronR d U) ^ 2
                let Qi := fun s i => windowBox d L (1 / (1 / polaronR d U)) (side s i * (1 / polaronR d U)) (center s i)
                let Ωzi := fun s i => liftTorusBox d L (center s i) (Ωs s ∩ Qi s i)
                (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
                (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
                  LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
                    electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
                (∀ X : Finset (Site d.toNat L), holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
                (∀ x y : Site d.toNat L,
                  |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤ ξ) ∧
                (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
                (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤ ξ * (h : ℝ)) ∧
                (∀ s,
                  1 ≤ s₀ s ∧
                  η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ s : ℝ)) ∧
                  Real.sqrt μ * (2 ^ n₀ * (s₀ s : ℝ)) ≤ η_scale ∧
                  (∀ i, 0 < side s i ∧ side s i ≤ C_box / (1 / polaronR d U) ∧ side s i < (L : ℝ) / 2) ∧
                  (∀ i x, 0 ≤ η s i x ∧ η s i x ≤ 1) ∧
                  (∀ x, ∑ i, (η s i x) ^ 2 = 1) ∧
                  (∀ i x, η s i x ≠ 0 → x ∈ Qi s i) ∧
                  (∀ x y, (torusGraph d.toNat L).Adj x y →
                    ∑ i, (η s i x - η s i y) ^ 2 ≤ ξ * (1 / polaronR d U) ^ 2) ∧
                  (∑ i, ((Qi s i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ξ ∧
                  ((Finset.univ.filter fun x : Site d.toNat L =>
                      ¬∃ i, ∀ y ∈ windowBox d L (1 / (1 / polaronR d U)) ℓ' x, η s i y = 1).card : ℝ) /
                    (torusSites d L : ℝ) ≤ ξ ∧
                  (∀ ω, 0 ≤ pw s ω) ∧ (∑ ω, pw s ω = 1) ∧
                  (∀ ω i, (∀ x ∈ Ωzi s i, ∑ a : Fin 2, ‖χ s ω i x a‖ ^ 2 = 1) ∧
                    IsAdmissibleGamma (Ωzi s i) (χ s ω i) (Γ s ω i)) ∧
                  (∀ ω, ∑ i, (Γ s ω i).trace.re ≤ (h : ℝ)) ∧
                  (∑ ω, pw s ω * ∑ i, (Γ s ω i).trace.re =
                    ∑ x ∈ Ωs s, stateExpect (emptyOp x) (ρs s))) ∧
                kappaConst d * (h : ℝ) * polaronR d U ^ (-2 : ℤ) +
                  ∑ s, w s * ∑ ω, pw s ω * ∑ i,
                    HubbardFerro.excessX d n₀ (s₀ s) μ (Ωzi s i) (χ s ω i) (Γ s ω i) -
                  ξ * ((torusSites d L : ℝ) * exchangeJ U) ≤
                stateDopingY d L U h ρ := by
  have hd_pos := dim_toReal_pos d
  have hnat : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  have ha_pos := exchangeDensity_pos d
  have hκ_pos := kappaConst_pos d
  have hρ_pos := rhoStarConst_pos d
  have hρ_lt1 := rhoStar_lt_one d
  obtain ⟨C_ex, hCex_pos, hdop⟩ := tJ_doping_lower_of_cell_meas d
  -- Choose `ζ ≤ ξ` and `τ` small depending ONLY on `(d, ξ)`!
  let ζ : ℝ := min ξ (ξ / (8 * (rhoStarConst d * (kappaConst d + 3) + 1)))
  have hζ_pos : 0 < ζ := lt_min hξ (by positivity)
  have hζ_le_ξ : ζ ≤ ξ := min_le_left _ _
  have hζ_le1 : ζ ≤ 1 := hζ_le_ξ.trans hξ1.le
  let τ : ℝ := min (exchangeDensity d.toNat / 2) (ξ / 8)
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ_lt_a : τ < exchangeDensity d.toNat := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨n₀, hn₀, hD1⟩ := HubbardFerro.Hooks.hook_D1_eq33_retained_excess_fn
    d ζ (kappaConst d) (kappaConst d) ℓ' hζ_pos hζ_le1 hκ_pos le_rfl hℓ'
  refine ⟨n₀, hn₀, fun η_max hηmax μ_max hμmax => ?_⟩
  obtain ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs_pos, hηs_le, hε₀_pos, hε₀_sq, hC₁_pos, hCbox_pos, hQ₀_pos, hmain⟩ :=
    hD1 η_max hηmax μ_max hμmax
  -- Scales `l(R)`, `q(R)` as `R → ∞`
  let l_of : ℝ → ℕ := fun R => Nat.floor (R ^ ((d.toReal + 1) / (2 * d.toReal)))
  let q_of : ℝ → ℕ := fun R => Nat.ceil (Real.sqrt (((l_of R : ℝ) ^ d.toNat) / R))
  obtain ⟨h1l, h1q, hl2R2, hRq_ld, hlR⟩ := cell_scales_tendsto d
  -- Choose `R_ξ` large enough depending ONLY on `(d, ξ, ζ, τ, ε₀, C₁, Q₀, C_ex)`
  have hev : ∀ᶠ R : ℝ in atTop,
      1 ≤ R ∧
      1 / R ≤ ε₀ ∧
      C₁ ≤ R ∧
      1 ≤ l_of R ∧
      100 * (l_of R : ℝ) / R ≤ 1 ∧
      1 ≤ q_of R ∧
      -- Spin error `C_ex * q / l^d ≤ C_ex * (R * q / l^d) ≤ ξ`
      C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) ≤ ξ ∧
      -- Kinetic error `2 * (2 √(κ+1) (C_ex R q / l^d) + (C_ex R q / l^d)^2) * ρ_* ≤ ξ / 4`
      2 * (2 * Real.sqrt (kappaConst d + 1) * (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) +
          (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) ^ 2) * rhoStarConst d ≤ ξ / 4 ∧
      -- Outside-hole bound `(2/τ) * (C_ex l^2 / R^2 * (κ+1) + C_ex / q) ≤ min ξ (ξ / (8 Q₀ ρ_* + 1))`
      (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
          C_ex * (1 / (q_of R : ℝ))) ≤ min ξ (ξ / (8 * Q₀ * rhoStarConst d + 1)) ∧
      -- Exchange cell error `2 * C_ex * (1/l + 1/q) ≤ ξ / 4`
      2 * C_ex * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤ ξ / 4 := by
    have h_R1 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
    have h_Rε : ∀ᶠ R : ℝ in atTop, 1 / R ≤ ε₀ := by
      filter_upwards [eventually_ge_atTop (1 / ε₀)] with R hR
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hR)]
      have := (div_le_iff₀ hε₀_pos).mp hR; linarith
    have h_RC1 : ∀ᶠ R : ℝ in atTop, C₁ ≤ R := eventually_ge_atTop C₁
    have h_l1 : ∀ᶠ R : ℝ in atTop, 1 ≤ l_of R := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hge1 : ((1 : ℕ) : ℝ) ≤ R ^ ((d.toReal + 1) / (2 * d.toReal)) := by
        simpa using Real.one_le_rpow hR (by positivity : (0 : ℝ) ≤ (d.toReal + 1) / (2 * d.toReal))
      exact Nat.le_floor hge1
    have h_100l : ∀ᶠ R : ℝ in atTop, 100 * (l_of R : ℝ) / R ≤ 1 := by
      have ht : Tendsto (fun R : ℝ => 100 * ((l_of R : ℝ) / R)) atTop (𝓝 0) := by
        have h := hlR.const_mul 100; rwa [mul_zero] at h
      filter_upwards [ht.eventually (Iic_mem_nhds one_pos)] with R hR
      linarith only [hR, show 100 * (l_of R : ℝ) / R = 100 * ((l_of R : ℝ) / R) by ring]
    have h_q1 : ∀ᶠ R : ℝ in atTop, 1 ≤ q_of R := by
      filter_upwards [h_l1, eventually_ge_atTop (1 : ℝ)] with R hl1 hR1
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
        (Real.sqrt_pos.mpr (div_pos (pow_pos (by exact_mod_cast hl1) _) (by linarith)))).ne'
    have h_spin : ∀ᶠ R : ℝ in atTop,
        C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) ≤ ξ := by
      have ht : Tendsto (fun R : ℝ => C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) atTop (𝓝 0) := by
        have h := hRq_ld.const_mul C_ex; rwa [mul_zero] at h
      exact ht.eventually (Iic_mem_nhds hξ)
    have h_kin : ∀ᶠ R : ℝ in atTop,
        2 * (2 * Real.sqrt (kappaConst d + 1) * (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) +
            (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) ^ 2) * rhoStarConst d ≤ ξ / 4 := by
      have h1 : Tendsto (fun R : ℝ => C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) atTop (𝓝 0) := by
        have h := hRq_ld.const_mul C_ex; rwa [mul_zero] at h
      have ht : Tendsto (fun R : ℝ =>
          2 * (2 * Real.sqrt (kappaConst d + 1) * (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) +
            (C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)) ^ 2) * rhoStarConst d) atTop (𝓝 0) := by
        have h := (((h1.const_mul (2 * Real.sqrt (kappaConst d + 1))).add (h1.pow 2)).const_mul 2).mul_const
          (rhoStarConst d)
        simpa only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero] using h
      exact ht.eventually (Iic_mem_nhds (by positivity))
    have h_out : ∀ᶠ R : ℝ in atTop,
        (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
            C_ex * (1 / (q_of R : ℝ))) ≤ min ξ (ξ / (8 * Q₀ * rhoStarConst d + 1)) := by
      have ht : Tendsto (fun R : ℝ =>
          (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
            C_ex * (1 / (q_of R : ℝ)))) atTop (𝓝 0) := by
        have h := (((hl2R2.const_mul C_ex).mul_const (kappaConst d + 1)).add (h1q.const_mul C_ex)).const_mul (2 / τ)
        simpa only [mul_zero, zero_mul, add_zero] using h
      exact ht.eventually (Iic_mem_nhds (lt_min hξ (by positivity)))
    have h_ex : ∀ᶠ R : ℝ in atTop,
        2 * C_ex * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) ≤ ξ / 4 := by
      have ht : Tendsto (fun R : ℝ => 2 * C_ex * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ))) atTop (𝓝 0) := by
        have h := (h1l.add h1q).const_mul (2 * C_ex)
        simpa only [add_zero, mul_zero] using h
      exact ht.eventually (Iic_mem_nhds (by positivity))
    filter_upwards [h_R1, h_Rε, h_RC1, h_l1, h_100l, h_q1, h_spin, h_kin, h_out, h_ex] with
      R h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨R_raw, hR_spec⟩ := Filter.eventually_atTop.mp hev
  let R_ξ : ℝ := max 1 (max (1 / ε₀) (max C₁ R_raw))
  have hRξ_pos : 0 < R_ξ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hRξ_μ : kappaConst d / R_ξ ^ 2 ≤ μ_max η_scale := by
    have h1 : 1 / R_ξ ≤ ε₀ := by
      have hge : 1 / ε₀ ≤ R_ξ := (le_max_left _ _).trans (le_max_right _ _)
      rw [div_le_iff₀ hRξ_pos]
      have := (div_le_iff₀ hε₀_pos).mp hge; linarith
    have h2 : (1 / R_ξ) ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc kappaConst d / R_ξ ^ 2 = kappaConst d * (1 / R_ξ) ^ 2 := by ring
      _ ≤ kappaConst d * ε₀ ^ 2 := mul_le_mul_of_nonneg_left h2 hκ_pos.le
      _ ≤ μ_max η_scale := hε₀_sq
  refine ⟨η_scale, R_ξ, C_box, hηs_pos, hηs_le, hRξ_pos, hRξ_μ, hCbox_pos, ?_⟩
  intro L h _ U ρ hL hU hRge hLR hh1 hdens hρpos hρtr hρsupp hYρ_le
  set R : ℝ := polaronR d U
  have hR_raw : R_raw ≤ R := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hRge
  obtain ⟨hR1, hRε, hRC1, hl1, h100l_div, hq1, hspin_err, hkin_err, hout_err, hex_err⟩ := hR_spec R hR_raw
  have hR_pos : 0 < R := by linarith
  have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hN_pos : (0 : ℝ) < (torusSites d L : ℝ) := by
    unfold torusSites; push_cast; exact pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
  have hR2J : R ^ 2 * exchangeJ U = R ^ (-d.toReal) := by
    have hRpow : R ^ (-(d.toReal + 2)) = exchangeJ U := by
      dsimp only [R]; unfold polaronR
      rw [← Real.rpow_mul hJ_pos.le]
      have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
        field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_one]
    rw [← hRpow, ← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos]
    congr 1; push_cast; ring
  have hRneg2 : R ^ (-2 : ℤ) = (1 / R) ^ 2 := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, one_div, inv_pow]
  -- `h ≤ N` and `h R^{-2} ≤ ρ_* N J`
  have hhN : h ≤ torusSites d L := by
    have h1 : (h : ℝ) * R ^ d.toReal ≤ rhoStarConst d * (torusSites d L : ℝ) :=
      (div_le_iff₀ hN_pos).mp hdens
    have hRd_ge1 : 1 ≤ R ^ d.toReal := Real.one_le_rpow hR1 hd_pos.le
    have h2 : (h : ℝ) ≤ (torusSites d L : ℝ) := by nlinarith only [h1, hRd_ge1, hh_pos, hρ_lt1, hN_pos]
    exact_mod_cast h2
  have hhR2_le_NJ : (h : ℝ) * (1 / R) ^ 2 ≤ rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) := by
    have h1 : (h : ℝ) * R ^ d.toReal ≤ rhoStarConst d * (torusSites d L : ℝ) :=
      (div_le_iff₀ hN_pos).mp hdens
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ R ^ (-d.toReal) * (1 / R) ^ 2)
    have hlhs : (h : ℝ) * R ^ d.toReal * (R ^ (-d.toReal) * (1 / R) ^ 2) = (h : ℝ) * (1 / R) ^ 2 := by
      calc _ = (h : ℝ) * (R ^ d.toReal * R ^ (-d.toReal)) * (1 / R) ^ 2 := by ring
        _ = (h : ℝ) * (1 / R) ^ 2 := by rw [← Real.rpow_add hR_pos]; simp
    have hrhs : rhoStarConst d * (torusSites d L : ℝ) * (R ^ (-d.toReal) * (1 / R) ^ 2) =
        rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) := by
      rw [← hR2J]; field_simp [hR_pos.ne']
    linarith only [h2, hlhs, hrhs]
  have h100l : 100 * l_of R ≤ L := by
    have h1 : (100 * l_of R : ℝ) ≤ R := by
      have := (div_le_iff₀ hR_pos).mp h100l_div; linarith
    have h2 : R ≤ (L : ℝ) := by
      have : 1 * R ≤ R_ξ * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR_pos.le
      linarith
    exact_mod_cast (h1.trans h2)
  have hK_le_Y : stateExpect (torusKOp d L h) ρ ≤ stateDopingY d L U h ρ :=
    stateExpect_torusKOp_le_stateDopingY d L h U hL hU ρ hρpos hρtr (hρsupp.trans inf_le_left)
  have hK_le_big : stateExpect (torusKOp d L h) ρ ≤ (kappaConst d + 1) * (h : ℝ) * (1 / R) ^ 2 := by
    rw [hRneg2] at hYρ_le; exact hK_le_Y.trans hYρ_le
  -- Apply Hook E1 (`tJ_doping_lower_of_cell_meas`)
  obtain ⟨hK0, M, w, ρs, Ωs, hw0, hw1, hρs, hhole, hspin, hkin_meas, hp0, hpout_meas, hdop_meas⟩ :=
    hdop L (l_of R) (q_of R) h U τ ρ hL hU hl1 h100l hq1 hh1 hhN hτ_pos hτ_lt_a hρpos hρtr hρsupp
  -- Apply Hook D-1(b) (`hmain`) to every `(ρs s, Ωs s)` at `ε = 1 / R`, `μ = κ_d / R^2`!
  have hL_ge_C1 : C₁ / (1 / R) ≤ (L : ℝ) := by
    rw [one_div, div_inv_eq_mul]
    have : C₁ * R ≤ R_ξ * R :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hR_pos.le
    linarith
  let μ : ℝ := kappaConst d * (1 / R) ^ 2
  have hD1_s : ∀ s : Fin M,
      ∃ (s₀ nW : ℕ)
        (center : Fin nW → Site d.toNat L)
        (side : Fin nW → ℝ)
        (η : Fin nW → Site d.toNat L → ℝ)
        (mL : ℕ) (pw : Fin mL → ℝ)
        (χ : Fin mL → Fin nW → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
        (Γ : Fin mL → (i : Fin nW) →
          let Qi := windowBox d L (1 / (1 / R)) (side i * (1 / R)) (center i)
          let Ωzi := liftTorusBox d L (center i) (Ωs s ∩ Qi)
          Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
        let Qi := fun i => windowBox d L (1 / (1 / R)) (side i * (1 / R)) (center i)
        let Ωzi := fun i => liftTorusBox d L (center i) (Ωs s ∩ Qi i)
        1 ≤ s₀ ∧
        η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
        Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
        (∀ i, 0 < side i ∧ side i ≤ C_box / (1 / R) ∧ side i < (L : ℝ) / 2) ∧
        (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
        (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
        (∀ i x, η i x ≠ 0 → x ∈ Qi i) ∧
        (∀ x y, (torusGraph d.toNat L).Adj x y →
          ∑ i, (η i x - η i y) ^ 2 ≤ ζ * (1 / R) ^ 2) ∧
        (∑ i, ((Qi i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ζ ∧
        ((Finset.univ.filter fun x : Site d.toNat L =>
            ¬∃ i, ∀ y ∈ windowBox d L (1 / (1 / R)) ℓ' x, η i y = 1).card : ℝ) /
          (torusSites d L : ℝ) ≤ ζ ∧
        (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
        (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
          IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
        (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h : ℝ)) ∧
        (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re =
          ∑ x ∈ Ωs s, stateExpect (emptyOp x) (ρs s)) ∧
        μ * (h : ℝ) - (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ) -
          ζ * (1 / R) ^ 2 * (h : ℝ) +
          ∑ ω, pw ω * ∑ i, HubbardFerro.excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
        (1 + ζ) * stateExpect (torusKOp d L h) (ρs s) +
          Q₀ * (1 / R) ^ 2 * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) := fun s =>
    hmain (1 / R) μ L h (ρs s) (Ωs s) (by positivity) hRε hL_ge_C1 le_rfl le_rfl
      hh1 hhN (hρs s).1 (hρs s).2.1 (hρs s).2.2
  -- Extract dependent functions via `Classical.choose`
  choose s₀ nW center side η mL pw χ Γ hspec using hD1_s
  refine ⟨M, w, ρs, Ωs, s₀, nW, center, side, η, mL, pw, χ, Γ,
    hw0, hw1, hρs, hhole, ?_, hp0, ?_, ?_, ?_⟩
  · -- Spin error `≤ ξ`
    intro x y
    calc |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)|
        ≤ C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat := hspin x y
      _ ≤ C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) := by
          have h1 : (q_of R : ℝ) ≤ R * (q_of R : ℝ) := by
            have := mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg (α := ℝ) (q_of R)); linarith
          have h2 : C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat ≤
              C_ex * (R * (q_of R : ℝ)) / (l_of R : ℝ) ^ d.toNat := by gcongr
          linarith only [h2,
            show C_ex * (R * (q_of R : ℝ)) / (l_of R : ℝ) ^ d.toNat =
              C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat) by ring]
      _ ≤ ξ := hspin_err
  · -- Outside-hole bound `≤ ξ * h`
    have hstep : (2 / τ) * (C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ +
          C_ex / (q_of R : ℝ) * (h : ℝ)) ≤
        (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
          C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) := by
      have h1 : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ ≤
          C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hK_le_big (by positivity : 0 ≤ C_ex * (l_of R : ℝ) ^ 2)
        have heq : C_ex * (l_of R : ℝ) ^ 2 * ((kappaConst d + 1) * (h : ℝ) * (1 / R) ^ 2) =
            C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) := by ring
        linarith only [hmul, heq]
      have h2 : C_ex / (q_of R : ℝ) * (h : ℝ) = C_ex * (1 / (q_of R : ℝ)) * (h : ℝ) := by ring
      have h3 : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C_ex / (q_of R : ℝ) * (h : ℝ) ≤
          (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) + C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) := by
        linarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / τ)
      linarith only [h4]
    exact hpout_meas.trans (hstep.trans (mul_le_mul_of_nonneg_right (hout_err.trans (min_le_left _ _)) hh_pos.le))
  · -- Per-`s` Hook D-1(b) properties (weakening `ζ ≤ ξ`)
    intro s
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ := hspec s
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, h11, h12, h13, h14, h15⟩
    · intro x y hxy; exact (h8 x y hxy).trans (by gcongr)
    · exact h9.trans (by linarith only [hζ_le_ξ])
    · exact h10.trans hζ_le_ξ
  · -- Final uniform excess inequality!
    -- Identity: `L_{1,d} μ^{1+d/2} = a J`
    have hLμ_eq : fermiL1 d * μ ^ (1 + d.toReal / 2) = exchangeDensity d.toNat * exchangeJ U := by
      dsimp only [μ]
      rw [Real.mul_rpow hκ_pos.le (by positivity), one_div, inv_pow,
        Real.inv_rpow (sq_nonneg R), ← Real.rpow_neg (sq_nonneg R),
        ← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]
      have he1 : (2 : ℕ) * -(1 + d.toReal / 2) = -(d.toReal + 2) := by push_cast; ring
      have hRpow : R ^ (-(d.toReal + 2)) = exchangeJ U := by
        dsimp only [R]; unfold polaronR
        rw [← Real.rpow_mul hJ_pos.le]
        have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
          field_simp [(show d.toReal + 2 ≠ 0 by linarith)]
        rw [hexp, Real.rpow_one]
      rw [he1, hRpow, ← mul_assoc, L_one_mul_kappa_rpow_eq_a d]
    -- Average Hook D-1(b) inequality over `w s`
    let EΩ : ℝ := ∑ s : Fin M, w s * ((Ωs s).card : ℝ)
    have hEΩ_le_N : EΩ ≤ (torusSites d L : ℝ) := by
      dsimp only [EΩ]
      calc ∑ s : Fin M, w s * ((Ωs s).card : ℝ)
          ≤ ∑ s : Fin M, w s * (torusSites d L : ℝ) := by
            refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hw0 s)
            have hcard : (Finset.univ : Finset (Site d.toNat L)).card = torusSites d L := by
              rw [Finset.card_univ]; unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
            exact_mod_cast (Finset.card_le_univ (Ωs s)).trans_eq hcard
        _ = (torusSites d L : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
    have hD1_avg :
        μ * (h : ℝ) - (1 + ζ) * (exchangeDensity d.toNat * exchangeJ U) * EΩ -
          ζ * (1 / R) ^ 2 * (h : ℝ) +
          ∑ s, w s * ∑ ω, pw s ω * ∑ i,
            HubbardFerro.excessX d n₀ (s₀ s) μ
              (liftTorusBox d L (center s i) (Ωs s ∩ windowBox d L (1 / (1 / R)) (side s i * (1 / R)) (center s i)))
              (χ s ω i) (Γ s ω i) ≤
        (1 + ζ) * ∑ s, w s * stateExpect (torusKOp d L h) (ρs s) +
          Q₀ * (1 / R) ^ 2 * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) := by
      have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hspec s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hw0 s)
      have hlhs :
          ∑ s : Fin M, w s * (μ * (h : ℝ) -
            (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ) -
            ζ * (1 / R) ^ 2 * (h : ℝ) +
            ∑ ω, pw s ω * ∑ i, HubbardFerro.excessX d n₀ (s₀ s) μ
              (liftTorusBox d L (center s i) (Ωs s ∩ windowBox d L (1 / (1 / R)) (side s i * (1 / R)) (center s i)))
              (χ s ω i) (Γ s ω i)) =
          μ * (h : ℝ) - (1 + ζ) * (exchangeDensity d.toNat * exchangeJ U) * EΩ -
            ζ * (1 / R) ^ 2 * (h : ℝ) +
            ∑ s, w s * ∑ ω, pw s ω * ∑ i,
              HubbardFerro.excessX d n₀ (s₀ s) μ
                (liftTorusBox d L (center s i) (Ωs s ∩ windowBox d L (1 / (1 / R)) (side s i * (1 / R)) (center s i)))
                (χ s ω i) (Γ s ω i) := by
        have hEΩ_term :
            ∑ s : Fin M, w s * ((1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs s).card : ℝ)) =
            (1 + ζ) * (exchangeDensity d.toNat * exchangeJ U) * EΩ := by
          dsimp only [EΩ]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← hLμ_eq]; ring
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hw1, one_mul, hEΩ_term]
      have hrhs :
          ∑ s : Fin M, w s * ((1 + ζ) * stateExpect (torusKOp d L h) (ρs s) +
            Q₀ * (1 / R) ^ 2 * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s)) =
          (1 + ζ) * ∑ s, w s * stateExpect (torusKOp d L h) (ρs s) +
            Q₀ * (1 / R) ^ 2 * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring)
      linarith only [hsum, hlhs, hrhs]
    -- Bound each error term in terms of `N J`!
    -- (1) Kinetic measurement perturbation: `(1 + ζ) (∑ w_s ⟨K⟩_s - ⟨K⟩_ρ) ≤ (ξ / 4) N J`
    have hkin_diff : (1 + ζ) * (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) -
          stateExpect (torusKOp d L h) ρ) ≤ (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) := by
      set α : ℝ := C_ex * (R * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat)
      have hα_nn : 0 ≤ α := by positivity
      have hterm_eq : C_ex * (q_of R : ℝ) / (l_of R : ℝ) ^ d.toNat * Real.sqrt (h : ℝ) =
          α * (Real.sqrt (h : ℝ) * (1 / R)) := by dsimp only [α]; field_simp [hR_pos.ne']
      have hsq_K : Real.sqrt (stateExpect (torusKOp d L h) ρ) ≤
          Real.sqrt (kappaConst d + 1) * (Real.sqrt (h : ℝ) * (1 / R)) := by
        have h1 := Real.sqrt_le_sqrt hK_le_big
        have h2 : Real.sqrt ((kappaConst d + 1) * (h : ℝ) * (1 / R) ^ 2) =
            Real.sqrt (kappaConst d + 1) * (Real.sqrt (h : ℝ) * (1 / R)) := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ (kappaConst d + 1) * (h : ℝ)),
            Real.sqrt_mul (by positivity : 0 ≤ kappaConst d + 1),
            Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / R)]
          ring
        linarith only [h1, h2]
      have hdiff1 : ∑ s, w s * stateExpect (torusKOp d L h) (ρs s) - stateExpect (torusKOp d L h) ρ ≤
          (2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) * ((h : ℝ) * (1 / R) ^ 2) := by
        have hsq := Real.sq_sqrt hK0
        have hsqh := Real.sq_sqrt hh_pos.le
        rw [hterm_eq] at hkin_meas
        have hcross : 2 * Real.sqrt (stateExpect (torusKOp d L h) ρ) * (α * (Real.sqrt (h : ℝ) * (1 / R))) ≤
            2 * Real.sqrt (kappaConst d + 1) * α * ((h : ℝ) * (1 / R) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_right hsq_K (by positivity : 0 ≤ 2 * (α * (Real.sqrt (h : ℝ) * (1 / R))))
          have h2 : Real.sqrt (kappaConst d + 1) * (Real.sqrt (h : ℝ) * (1 / R)) *
              (2 * (α * (Real.sqrt (h : ℝ) * (1 / R)))) =
              2 * Real.sqrt (kappaConst d + 1) * α * ((Real.sqrt (h : ℝ) ^ 2) * (1 / R) ^ 2) := by ring
          rw [hsqh] at h2
          linarith only [h1, h2]
        have hsq_term : (α * (Real.sqrt (h : ℝ) * (1 / R))) ^ 2 = α ^ 2 * ((h : ℝ) * (1 / R) ^ 2) := by
          calc _ = α ^ 2 * ((Real.sqrt (h : ℝ) ^ 2) * (1 / R) ^ 2) := by ring
            _ = _ := by rw [hsqh]
        nlinarith only [hkin_meas, hsq, hcross, hsq_term]
      have h1ζ_le2 : 1 + ζ ≤ 2 := by linarith only [hζ_le1]
      calc (1 + ζ) * (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) - stateExpect (torusKOp d L h) ρ)
          ≤ 2 * ((2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) * ((h : ℝ) * (1 / R) ^ 2)) := by
            have hnn : 0 ≤ (2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) * ((h : ℝ) * (1 / R) ^ 2) := by positivity
            have h1 := mul_le_mul_of_nonneg_left hdiff1 (by positivity : 0 ≤ 1 + ζ)
            have h2 := mul_le_mul_of_nonneg_right h1ζ_le2 hnn
            linarith only [h1, h2]
        _ ≤ 2 * ((2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) *
              (rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U))) := by
            gcongr
        _ = (2 * (2 * Real.sqrt (kappaConst d + 1) * α + α ^ 2) * rhoStarConst d) *
              ((torusSites d L : ℝ) * exchangeJ U) := by ring
        _ ≤ (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) :=
            mul_le_mul_of_nonneg_right hkin_err (by positivity)
    -- (2) Outside-hole term: `Q₀ R^{-2} ∑ w_s ∑_{x ∉ Ω_s} ⟨p_x⟩_s ≤ (ξ / 8) N J`
    have hout_NJ : Q₀ * (1 / R) ^ 2 * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
        (ξ / 8) * ((torusSites d L : ℝ) * exchangeJ U) := by
      have hstep : ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
          (ξ / (8 * Q₀ * rhoStarConst d + 1)) * (h : ℝ) := by
        have h1 : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ ≤
            C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hK_le_big (by positivity : 0 ≤ C_ex * (l_of R : ℝ) ^ 2)
          have heq : C_ex * (l_of R : ℝ) ^ 2 * ((kappaConst d + 1) * (h : ℝ) * (1 / R) ^ 2) =
              C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) := by ring
          linarith only [hmul, heq]
        have h2 : (2 / τ) * (C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ +
              C_ex / (q_of R : ℝ) * (h : ℝ)) ≤
            (2 / τ) * (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) +
              C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) := by
          have h3 : C_ex / (q_of R : ℝ) * (h : ℝ) = C_ex * (1 / (q_of R : ℝ)) * (h : ℝ) := by ring
          have hsum_le : C_ex * (l_of R : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C_ex / (q_of R : ℝ) * (h : ℝ) ≤
              (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) + C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) := by
            linarith only [h1, h3,
              show (C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) + C_ex * (1 / (q_of R : ℝ))) * (h : ℝ) =
                C_ex * (((l_of R : ℝ) ^ 2) / R ^ 2) * (kappaConst d + 1) * (h : ℝ) +
                C_ex * (1 / (q_of R : ℝ)) * (h : ℝ) by ring]
          have h4 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 / τ)
          linarith only [h4]
        exact hpout_meas.trans (h2.trans (mul_le_mul_of_nonneg_right (hout_err.trans (min_le_right _ _)) hh_pos.le))
      calc Q₀ * (1 / R) ^ 2 * ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s)
          ≤ Q₀ * (1 / R) ^ 2 * ((ξ / (8 * Q₀ * rhoStarConst d + 1)) * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (Q₀ * (ξ / (8 * Q₀ * rhoStarConst d + 1))) * ((h : ℝ) * (1 / R) ^ 2) := by ring
        _ ≤ (Q₀ * (ξ / (8 * Q₀ * rhoStarConst d + 1))) *
              (rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U)) :=
            mul_le_mul_of_nonneg_left hhR2_le_NJ (by positivity)
        _ = ((Q₀ * rhoStarConst d) / (8 * Q₀ * rhoStarConst d + 1)) * ξ *
              ((torusSites d L : ℝ) * exchangeJ U) := by ring
        _ ≤ (1 / 8 : ℝ) * ξ * ((torusSites d L : ℝ) * exchangeJ U) := by
            have hfrac : (Q₀ * rhoStarConst d) / (8 * Q₀ * rhoStarConst d + 1) ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac hξ.le) (by positivity)
        _ = (ξ / 8) * ((torusSites d L : ℝ) * exchangeJ U) := by ring
    -- (3) Combine `(1 + ζ) * hdop_meas` + `hD1_avg`!
    have hEΩ_nn : 0 ≤ EΩ := Finset.sum_nonneg fun s _ => mul_nonneg (hw0 s) (Nat.cast_nonneg _)
    have hdop_mul := mul_le_mul_of_nonneg_left hdop_meas (by positivity : 0 ≤ 1 + ζ)
    have hτ_term : (1 + ζ) * (τ * EΩ * exchangeJ U) ≤ (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) := by
      have h1 : 1 + ζ ≤ 2 := by linarith only [hζ_le1]
      have h2 : τ ≤ ξ / 8 := min_le_right _ _
      calc (1 + ζ) * (τ * EΩ * exchangeJ U)
          ≤ 2 * ((ξ / 8) * (torusSites d L : ℝ) * exchangeJ U) := by gcongr
        _ = (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) := by ring
    have hex_term : (1 + ζ) * (C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) * exchangeJ U) ≤
        (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) := by
      have h1 : 1 + ζ ≤ 2 := by linarith only [hζ_le1]
      calc (1 + ζ) * (C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) * exchangeJ U)
          ≤ (2 * C_ex * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ))) * ((torusSites d L : ℝ) * exchangeJ U) := by
            have := mul_le_mul_of_nonneg_right h1
              (by positivity : 0 ≤ C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) * exchangeJ U)
            linarith only [this]
        _ ≤ (ξ / 4) * ((torusSites d L : ℝ) * exchangeJ U) :=
            mul_le_mul_of_nonneg_right hex_err (by positivity)
    have hζ_term : ζ * stateDopingY d L U h ρ + ζ * (1 / R) ^ 2 * (h : ℝ) ≤
        (ξ / 8) * ((torusSites d L : ℝ) * exchangeJ U) := by
      have hY_le_NJ : stateDopingY d L U h ρ ≤
          (kappaConst d + 1) * rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) := by
        have hYρ_le' : stateDopingY d L U h ρ ≤ (kappaConst d + 1) * ((h : ℝ) * (1 / R) ^ 2) := by
          rw [hRneg2] at hYρ_le; linarith only [hYρ_le]
        calc stateDopingY d L U h ρ ≤ (kappaConst d + 1) * ((h : ℝ) * (1 / R) ^ 2) := hYρ_le'
          _ ≤ (kappaConst d + 1) * (rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U)) :=
              mul_le_mul_of_nonneg_left hhR2_le_NJ (by positivity)
          _ = _ := by ring
      have hsum_le : stateDopingY d L U h ρ + (1 / R) ^ 2 * (h : ℝ) ≤
          (rhoStarConst d * (kappaConst d + 3) + 1) * ((torusSites d L : ℝ) * exchangeJ U) := by
        have hnn : 0 ≤ (rhoStarConst d + 1) * ((torusSites d L : ℝ) * exchangeJ U) := by positivity
        linarith only [hY_le_NJ, hhR2_le_NJ, hnn,
          show (1 / R) ^ 2 * (h : ℝ) = (h : ℝ) * (1 / R) ^ 2 by ring,
          show (rhoStarConst d * (kappaConst d + 3) + 1) * ((torusSites d L : ℝ) * exchangeJ U) =
            (kappaConst d + 1) * rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) +
            rhoStarConst d * ((torusSites d L : ℝ) * exchangeJ U) +
            (rhoStarConst d + 1) * ((torusSites d L : ℝ) * exchangeJ U) by ring]
      have hζ_le : ζ * (rhoStarConst d * (kappaConst d + 3) + 1) ≤ ξ / 8 := by
        have hden : 0 < rhoStarConst d * (kappaConst d + 3) + 1 := by positivity
        have h1 : ζ ≤ ξ / (8 * (rhoStarConst d * (kappaConst d + 3) + 1)) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 hden.le
        have h3 : ξ / (8 * (rhoStarConst d * (kappaConst d + 3) + 1)) * (rhoStarConst d * (kappaConst d + 3) + 1) =
            ξ / 8 := by field_simp [hden.ne']
        linarith only [h2, h3]
      calc ζ * stateDopingY d L U h ρ + ζ * (1 / R) ^ 2 * (h : ℝ)
          = ζ * (stateDopingY d L U h ρ + (1 / R) ^ 2 * (h : ℝ)) := by ring
        _ ≤ ζ * ((rhoStarConst d * (kappaConst d + 3) + 1) * ((torusSites d L : ℝ) * exchangeJ U)) :=
            mul_le_mul_of_nonneg_left hsum_le hζ_pos.le
        _ = (ζ * (rhoStarConst d * (kappaConst d + 3) + 1)) * ((torusSites d L : ℝ) * exchangeJ U) := by ring
        _ ≤ (ξ / 8) * ((torusSites d L : ℝ) * exchangeJ U) :=
            mul_le_mul_of_nonneg_right hζ_le (by positivity)
    -- Assemble all inequalities!
    have hμh_eq : μ * (h : ℝ) = kappaConst d * (h : ℝ) * R ^ (-2 : ℤ) := by
      dsimp only [μ]; rw [hRneg2]; ring
    have hdop_expand :
        (1 + ζ) * (stateExpect (torusKOp d L h) ρ +
          exchangeJ U * ((exchangeDensity d.toNat - τ) * EΩ -
            C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)))) =
        (1 + ζ) * stateExpect (torusKOp d L h) ρ +
        (1 + ζ) * (exchangeDensity d.toNat * exchangeJ U) * EΩ -
        (1 + ζ) * (τ * EΩ * exchangeJ U) -
        (1 + ζ) * (C_ex * (torusSites d L : ℝ) * (1 / (l_of R : ℝ) + 1 / (q_of R : ℝ)) * exchangeJ U) := by
      ring
    linarith only [hD1_avg, hdop_mul, hdop_expand, hkin_diff, hout_NJ, hτ_term, hex_term, hζ_term, hμh_eq]

end HubbardSurface.Sec3
