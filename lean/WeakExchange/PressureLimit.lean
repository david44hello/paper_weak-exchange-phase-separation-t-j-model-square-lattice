-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Pressure
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-- As J decreases to zero the pressure tends to zero in scaled units, uniformly
in the choice of a supporting line at the prescribed density. -/
theorem pressure_small (d : Dim) {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1)
    (ht : ∀ᶠ J : ℝ in 𝓝[>] 0, HasEnergyLimit d J) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℝ in 𝓝[>] 0,
      ∀ m : ℝ, Supports (energy d J) (cutoff d J ν) m →
        0 ≤ pressure (energy d J) (cutoff d J ν) m / J ∧
        pressure (energy d J) (cutoff d J ν) m / J < ε := by
  intro ε he
  let ζ := ε / (1 + 1 / ν) / 2
  have hz : 0 < ζ := by unfold ζ; positivity
  have hsmall : ζ + ζ / ν < ε := by
    have heq : ζ * (1 + 1 / ν) = ε / 2 := by unfold ζ; field_simp
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one] at heq
    linarith
  have hsub : ∀ᶠ J : ℝ in 𝓝[>] 0, J < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, ht, volume_bounds d hz, hsub] with J hj ht' hv hJ
  change 0 < J at hj
  have hV := hv ht'
  have hr := Sec1.rhoStarConst_pos d
  have hpow := Real.rpow_pos_of_pos hj (densExp d)
  have hc : rhoStarConst d * J ^ densExp d ≤ 1 :=
    (mul_le_of_le_one_right hr.le
      (Real.rpow_le_one hj.le hJ.le (dens_pos d).le)).trans (Sec1.rhoStar_lt_one d).le
  intro m hm
  obtain ⟨_, hu⟩ := support_bounds hj hν hν' hz hc hV hm
  obtain ⟨hxp, hx⟩ := below_edge d hj hν hν'
  have hlo := hV.1 _ ⟨hxp.le, hx.trans hc⟩
  refine ⟨div_nonneg (pressure_nonneg hm) hj.le, ?_⟩
  have hx' := hx.trans (mul_le_of_le_one_left hpow.le (Sec1.rhoStar_lt_one d).le)
  have hmid : (J ^ costExp d)⁻¹ * pressure (energy d J) (cutoff d J ν) m <
      ε * J ^ densExp d := by
    unfold pressure
    have h1 := mul_le_mul_of_nonneg_right hu hxp.le
    have h2 := mul_le_mul_of_nonneg_left hx' (show 0 ≤ ζ + ζ / ν by positivity)
    linarith only [hlo, h1, h2, mul_lt_mul_of_pos_right hsmall hpow]
  rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)] at hmid
  rw [div_lt_iff₀ hj]
  convert hmid using 1
  rw [mul_assoc, mul_comm (J ^ densExp d), scale_product d hj]

/-- Equation (2.5), uniform lower estimate over all finite hole numbers at fixed J. -/
theorem uniform_pressure {d : Dim} {J x m : ℝ}
    (ht : HasEnergyLimit d J) (hs : Supports (energy d J) x m) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L →
      ∀ h ≤ torusSites d L, -pressure (energy d J) x m - ε ≤
        finiteEnergy d J L h - m * holeDensity d L h := by
  intro ε he
  by_contra h
  rw [Filter.not_eventually] at h
  have hbad (n : ℕ) : ∃ L h : ℕ, n ≤ L ∧ IsEvenTorusSize L ∧ h ≤ torusSites d L ∧
      finiteEnergy d J L h - m * holeDensity d L h < -pressure (energy d J) x m - ε := by
    obtain ⟨L, hn, hL⟩ := (h.and_eventually (eventually_ge_atTop n)).exists
    push Not at hn
    obtain ⟨heven, k, hk, hlt⟩ := hn
    exact ⟨L, k, hL, heven, hk, hlt⟩
  choose L k hbig hsize hle hlt using hbad
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono hbig tendsto_id
  have hmem (n : ℕ) : holeDensity d (L n) (k n) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
     div_le_one_of_le₀ (Nat.cast_le.mpr (hle n)) (Nat.cast_nonneg _)⟩
  obtain ⟨y, hy, φ, hφ, hd⟩ := isCompact_Icc.tendsto_subseq hmem
  have he' := ht y hy (L ∘ φ) (k ∘ φ) (fun n => ⟨hsize _, hle _⟩) (hL.comp hφ.tendsto_atTop) hd
  have hu : energy d J y - m * y ≤ -pressure (energy d J) x m - ε :=
    le_of_tendsto (he'.sub (hd.const_mul m)) (Eventually.of_forall fun n => (hlt (φ n)).le)
  unfold pressure at hu
  linarith [hs y hy]

end WeakExchange
