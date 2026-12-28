-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardSurface.Sec7Ensemble

/-!
# The total volume and averaged errors in Step 1

Divide all averages by the number of holes. In these units the total trace
tends to one and the scaled Fermi density tends to the continuum density.
An absorption estimate bounds the scaled volume before passing to the limit.
-/

@[expose] public section
noncomputable section

namespace HubbardSurface.Sec7

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro HubbardSurface.Sec1
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate ENNReal

lemma scaled_μ_power (d : Dim) {R : ℝ} (hR : 0 < R) :
    (kappaConst d * R ^ (-2 : ℤ)) ^ (d.toReal / 2) =
      kappaConst d ^ (d.toReal / 2) * (R ^ d.toNat)⁻¹ := by
  rw [Real.mul_rpow (kappaConst_pos d).le (zpow_nonneg hR.le _), zpow_neg, zpow_two,
    ← sq R, Real.inv_rpow (sq_nonneg R)]
  have hd : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toReal, Dim.toNat]
  rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, Nat.cast_ofNat,
    show 2 * (d.toReal / 2) = (d.toNat : ℝ) by linarith, Real.rpow_natCast]

lemma scaled_fermiDensity (d : Dim) {R : ℝ} (hR : 0 < R) :
    fermiDensity d (kappaConst d * R ^ (-2 : ℤ)) = rhoStarConst d * (R ^ d.toNat)⁻¹ := by
  unfold rhoStarConst fermiDensity
  rw [scaled_μ_power d hR, mul_assoc]

namespace Retained

variable {d : Dim} {L : ℕ} [NeZero L] {R : ℝ} {h : ℕ} (A : Retained d L R h)


def scaledVolume := (R ^ d.toNat)⁻¹ * A.avg A.V
def scaledBoundary := (R ^ d.toNat)⁻¹ * A.avg A.boundary
def scaledDensity := R ^ d.toNat * fermiRho d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ))
def tail := R ^ d.toNat * ∑' z : Fin d.toNat → ℤ,
  if (A.t * R / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then
    ‖HubbardFerro.Excess.fermiLatKernel d A.n₀ A.s₀ (kappaConst d * R ^ (-2 : ℤ)) z‖ ^ 2
  else 0

lemma scaledVolume_nonneg : 0 ≤ A.scaledVolume :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg A.Rpos.le _)) (A.avg_nonneg A.V_nonneg)

lemma scaledBoundary_nonneg : 0 ≤ A.scaledBoundary :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg A.Rpos.le _)) (A.avg_nonneg A.boundary_nonneg)

lemma scaledDensity_nonneg : 0 ≤ A.scaledDensity :=
  mul_nonneg (pow_nonneg A.Rpos.le _)
    (integral_nonneg fun _ => by unfold fermiInd; split <;> norm_num)

lemma tail_nonneg : 0 ≤ A.tail :=
  mul_nonneg (pow_nonneg A.Rpos.le _) (tsum_nonneg fun z => by split <;> positivity)

lemma scaled_trace_error :
    |A.avg A.tr - A.scaledDensity * A.scaledVolume| ≤ 3 * A.avg A.error := by
  have hR := A.Rpos
  unfold scaledDensity scaledVolume
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
  exact A.avg_trace_error

lemma scaled_excess_bound :
    (kappaConst d * R ^ (-2 : ℤ))⁻¹ * A.avg A.X ≤ 2 * A.ε / kappaConst d := by
  have hκ := kappaConst_pos d
  refine (mul_le_mul_of_nonneg_left A.avg_X_le (inv_nonneg.mpr A.μpos.le)).trans ?_
  rw [inv_mul_eq_div, div_le_div_iff₀ A.μpos hκ]
  exact le_of_eq (by ring)

lemma scaled_error_bound :
    A.avg A.error ≤ A.C₂ * Real.sqrt ((kappaConst d ^ (d.toReal / 2) * A.scaledVolume) *
      (2 * A.ε / kappaConst d)) + A.C₂ * (2 * A.ε / kappaConst d) := by
  have he := A.avg_error_le
  dsimp only at he
  rw [scaled_μ_power d A.Rpos, mul_assoc _ ((R ^ d.toNat)⁻¹)] at he
  have hC := A.hC₂
  have hκ := kappaConst_pos d
  have hv := A.scaledVolume_nonneg
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left A.scaled_excess_bound ?_)) hC.le)
    (mul_le_mul_of_nonneg_left A.scaled_excess_bound hC.le))
  exact mul_nonneg (Real.rpow_nonneg hκ.le _) hv

lemma scaled_boundary_bound :
    A.scaledBoundary ≤ (2 * A.ε / kappaConst d) /
        (A.c₁ * kappaConst d ^ (d.toReal / 2)) := by
  have hκ := kappaConst_pos d
  have hc := A.hc₁
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ A.scaled_excess_bound
  rw [inv_mul_eq_div, le_div_iff₀ A.μpos]
  have hb := A.avg_boundary_le
  rw [Real.rpow_add A.μpos, Real.rpow_one, scaled_μ_power d A.Rpos] at hb
  unfold scaledBoundary
  exact le_trans (le_of_eq (by ring)) hb

end Retained

/-- Conditions on a sequence of decompositions, supplied by the choice of scales
in Lemma 7.1 and the near-minimal energy assumption. -/
structure RegularSequence (d : Dim) (ℓ : ℝ) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    {R : ℕ → ℝ} {h : ℕ → ℕ} (A : ∀ n, Retained d (L n) (R n) (h n)) : Prop where
  width : ∀ n, 4 * (ℓ + 3) ≤ (A n).t
  density : Tendsto (fun n => (A n).scaledDensity) atTop (𝓝 (rhoStarConst d))
  tail : Tendsto (fun n => (A n).tail) atTop (𝓝 0)
  small : Tendsto (fun n => (A n).ε) atTop (𝓝 0)
  growth : Tendsto (fun n => (A n).t ^ (d.toNat + 2) * (A n).ε) atTop (𝓝 0)
  constants : ∀ n, (A n).c₁ = (A 0).c₁ ∧ (A n).C₂ = (A 0).C₂ ∧ (A n).C₃ = (A 0).C₃

namespace RegularSequence

variable {d : Dim} {L : ℕ → ℕ} [∀ n, NeZero (L n)] {R : ℕ → ℝ} {h : ℕ → ℕ}
  {A : ∀ n, Retained d (L n) (R n) (h n)}

variable {ℓ : ℝ} (H : RegularSequence d ℓ A)

private lemma sqrt_factor {a v e : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (he : 0 ≤ e) :
    Real.sqrt (a * v * e) ≤ Real.sqrt (a * e) * (1 + v) := by
  rw [mul_right_comm, Real.sqrt_mul (mul_nonneg ha he)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)

private lemma volume_squeeze {v b f t w ε : ℝ}
    (htr : 1 - ε ≤ t ∧ t ≤ 1) (herr : |t - f * v| ≤ 3 * b)
    (hb : 3 * b ≤ w * (1 + v)) (hw : 0 ≤ w) (hf : w < f) :
    (1 - ε - w) / (f + w) ≤ v ∧ v ≤ (1 + w) / (f - w) := by
  rw [div_le_iff₀ (by linarith : 0 < f + w), le_div_iff₀ (by linarith : 0 < f - w)]
  constructor <;> linarith [(abs_le.mp herr).1, (abs_le.mp herr).2, htr.1, htr.2]

include H

lemma volume : Tendsto (fun n => (A n).scaledVolume) atTop (𝓝 (1 / rhoStarConst d)) := by
  let a := kappaConst d ^ (d.toReal / 2)
  let e (n : ℕ) := 2 * (A n).ε / kappaConst d
  let C := (A 0).C₂
  let w (n : ℕ) := 3 * (C * Real.sqrt (a * e n) + C * e n)
  have hκ := kappaConst_pos d
  have ha : 0 ≤ a := Real.rpow_nonneg hκ.le _
  have he (n) : 0 ≤ e n := div_nonneg (mul_nonneg (by norm_num) (A n).hε.le) hκ.le
  have hC : 0 < C := (A 0).hC₂
  have hw (n) : 0 ≤ w n := by have := he n; unfold w; positivity
  have ht : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (H.small.const_mul 2).div_const (kappaConst d)
  have hw0 : Tendsto w atTop (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero, add_zero] using
      (((ht.const_mul a).sqrt.const_mul C).add (ht.const_mul C)).const_mul 3
  have hρ := rhoStarConst_pos d
  have hlo := (((tendsto_const_nhds (x := (1 : ℝ))).sub H.small).sub hw0).div
    (H.density.add hw0) (by simpa using hρ.ne')
  have hhi := ((tendsto_const_nhds (x := (1 : ℝ))).add hw0).div
    (H.density.sub hw0) (by simpa using hρ.ne')
  simp only [add_zero, sub_zero] at hlo hhi
  have hboth : ∀ᶠ n in atTop,
      (1 - (A n).ε - w n) / ((A n).scaledDensity + w n) ≤ (A n).scaledVolume ∧
      (A n).scaledVolume ≤ (1 + w n) / ((A n).scaledDensity - w n) := by
    filter_upwards [hw0.eventually (gt_mem_nhds (half_pos hρ)),
      H.density.eventually (lt_mem_nhds (half_lt_self hρ))] with n hn₁ hn₂
    have hn := hn₁.trans hn₂
    have hv := (A n).scaledVolume_nonneg
    refine volume_squeeze (A n).avg_trace_bounds (A n).scaled_trace_error ?_ (hw n) hn
    have hb := (A n).scaled_error_bound
    rw [(H.constants n).2.1] at hb
    have hb' : (A n).avg (A n).error ≤ C * Real.sqrt (a * (A n).scaledVolume * e n) + C * e n := hb
    have h1 := mul_le_mul_of_nonneg_left (sqrt_factor ha hv (he n)) hC.le
    unfold w
    linarith only [hb', h1, mul_nonneg (mul_nonneg hC.le (he n)) hv]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2)

lemma errors : Tendsto (fun n => (A n).avg (A n).error) atTop (𝓝 0) := by
  have he := ((H.small.const_mul 2).div_const (kappaConst d))
  have hlim := ((((H.volume.const_mul (kappaConst d ^ (d.toReal / 2))).mul he).sqrt.const_mul
    (A 0).C₂).add (he.const_mul (A 0).C₂))
  simp only [mul_zero, zero_div, Real.sqrt_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (A n).avg_nonneg (A n).error_nonneg) fun n => ?_
  have hb := (A n).scaled_error_bound
  rw [(H.constants n).2.1] at hb
  exact hb

lemma wide_boundary : Tendsto (fun n => (A n).t ^ (d.toNat + 2) * (A n).scaledBoundary)
    atTop (𝓝 0) := by
  have hlim := ((H.growth.const_mul 2).div_const (kappaConst d)).div_const
    ((A 0).c₁ * kappaConst d ^ (d.toReal / 2))
  simp only [mul_zero, zero_div] at hlim
  have ht n := zero_le_one.trans (A n).ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => mul_nonneg (pow_nonneg (ht n) _) (A n).scaledBoundary_nonneg) fun n => ?_
  have hb := (A n).scaled_boundary_bound
  rw [(H.constants n).1] at hb
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg (ht n) _)).trans (le_of_eq (by ring))

lemma boundary : Tendsto (fun n => (A n).scaledBoundary) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H.wide_boundary
    (fun n => (A n).scaledBoundary_nonneg) fun n =>
      le_mul_of_one_le_left (A n).scaledBoundary_nonneg (one_le_pow₀ (A n).ht)

end RegularSequence

end HubbardSurface.Sec7
