-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeAngleTotal
public import SquareTJ.Crude55Scales
import Mathlib

/-!
# Lemma 5.1 in the mean over the surface and the partition (`SquareTJ.CrudeAngleFinal`)

`angleBound` proves `Crude55.AngleBound`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeAngle

open Filter Topology
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

/-- The error `ε_R` of Lemma 5.1. -/
def angleErr (ζ R : ℝ) : ℝ := |(windowSide ζ R : ℝ) / R| + Real.sqrt (hopErr R)

lemma angleErr_nonneg (ζ R : ℝ) : 0 ≤ angleErr ζ R :=
  add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

lemma tendsto_window_div {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun R : ℝ => (windowSide ζ R : ℝ) / R) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [windowSide_small hζ (2 / δ), eventually_gt_atTop (0 : ℝ)] with R h hR
  have h0 : (0 : ℝ) ≤ (windowSide ζ R : ℝ) / R := by positivity
  rw [dist_zero_right, Real.norm_of_nonneg h0, div_lt_iff₀ hR]
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h
  nlinarith

lemma tendsto_angleErr {ζ : ℝ} (hζ : 0 < ζ) : Tendsto (angleErr ζ) atTop (𝓝 0) := by
  have h1 := (tendsto_window_div hζ).abs
  have h2 := (Real.continuous_sqrt.tendsto 0).comp tendsto_hopErr
  rw [abs_zero] at h1
  rw [Real.sqrt_zero] at h2
  have h := h1.add h2
  rw [add_zero] at h
  exact h

/-- The factor of the number of holes. -/
lemma hole_factor_le {ζ R : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hR : 1 ≤ R) :
    R / ((smallCellSide2D R : ℝ) ^ 2 * (windowSide ζ R : ℝ)) ≤ Real.sqrt (hopErr R) := by
  have hR0 : 0 < R := by linarith
  have hl0 : (0 : ℝ) < (smallCellSide2D R : ℝ) :=
    lt_of_lt_of_le (by positivity) (smallCellSide_bounds hR).1
  have hϱ2 : R ≤ (windowSide ζ R : ℝ) ^ 2 := by
    refine le_trans ?_ (windowSide_lower hζ hR0.le)
    rw [le_div_iff₀ hζ]
    nlinarith
  have hϱ0 : (0 : ℝ) < (windowSide ζ R : ℝ) := by
    rcases (Nat.cast_nonneg (α := ℝ) (windowSide ζ R)).eq_or_lt with h | h
    · rw [← h] at hϱ2
      norm_num at hϱ2
      linarith
    · exact h
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : (R / ((smallCellSide2D R : ℝ) ^ 2 * (windowSide ζ R : ℝ))) ^ 2 ≤
      R / (smallCellSide2D R : ℝ) ^ 4 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 0 ≤ R * (smallCellSide2D R : ℝ) ^ 4 := by positivity
    calc R ^ 2 * (smallCellSide2D R : ℝ) ^ 4 = R * (smallCellSide2D R : ℝ) ^ 4 * R := by ring
      _ ≤ R * (smallCellSide2D R : ℝ) ^ 4 * (windowSide ζ R : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hϱ2 h2
      _ = _ := by ring
  refine h1.trans ?_
  unfold hopErr
  have h3 : 0 ≤ (smallCellSide2D R : ℝ) ^ 2 / R := by positivity
  linarith

/-- The constants of the two sides. -/
lemma collect {A B ς ζ R q top a e₁ e₂ K N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hς : 0 < ς)
    (hR : 0 < R) (hq : 0 < q) (hK : 0 ≤ K) (hN : 0 ≤ N) (hζ : 0 ≤ ζ) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (ha : R * a ≤ e₂) (htop : top ≤ (ζ + e₁) * R) :
    A / (ς * q) * (128 * a * N + 32 * B * top * K) ≤
      A / ς * (128 + 32 * B) / (q / R) * (ζ + (e₁ + e₂)) * (K + N / R ^ 2) := by
  have h1 : 128 * a * N ≤ 128 * ((ζ + (e₁ + e₂)) * R * (N / R ^ 2)) := by
    have h2 : a * N = R * a * (N / R ^ 2) * R := by field_simp
    have h3 : 0 ≤ N / R ^ 2 * R := by positivity
    have h4 : R * a * (N / R ^ 2 * R) ≤ (ζ + (e₁ + e₂)) * (N / R ^ 2 * R) :=
      mul_le_mul_of_nonneg_right (by linarith) h3
    nlinarith
  have h5 : 32 * B * top * K ≤ 32 * B * ((ζ + (e₁ + e₂)) * R * K) := by
    have h6 : top * K ≤ (ζ + (e₁ + e₂)) * R * K := by
      refine mul_le_mul_of_nonneg_right (htop.trans ?_) hK
      nlinarith
    calc 32 * B * top * K = 32 * B * (top * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  set G := (ζ + (e₁ + e₂)) * R
  have hG : 0 ≤ G := by positivity
  have hN2 : 0 ≤ N / R ^ 2 := by positivity
  have h7 : 128 * a * N + 32 * B * top * K ≤ (128 + 32 * B) * (G * (K + N / R ^ 2)) := by
    have h8 : 0 ≤ G * K := by positivity
    have h9 : 0 ≤ B * (G * (N / R ^ 2)) := by positivity
    nlinarith
  calc A / (ς * q) * (128 * a * N + 32 * B * top * K)
      ≤ A / (ς * q) * ((128 + 32 * B) * (G * (K + N / R ^ 2))) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by
        dsimp only [G]
        field_simp

/-- **Lemma 5.1 (`h:lem:texture2`)** in the mean over the surface and the partition. -/
theorem angleBound : AngleBound := by
  refine ⟨1 / 4, by norm_num, le_rfl, fun ς hς hς1 => ?_⟩
  have hC := winC_pos
  have hPc := priceConst_pos winC
  have hsc := Crude.sigmaConst_pos .d2
  refine ⟨18000 * winC / ς * (128 + 32 * (priceConst winC * Crude.sigmaConst .d2)),
    by positivity, fun ζ hζ hζ1 => ⟨angleErr ζ, angleErr_nonneg ζ, tendsto_angleErr hζ, ?_⟩⟩
  have hwin := tendsto_windowSide hζ
  have hsmall := tendsto_smallCellSide
  filter_upwards [eventually_ge_atTop (1 : ℝ), hwin.eventually_ge_atTop (4 + 2 * winC),
    hsmall.eventually_ge_atTop 2, small_le_window hζ (by linarith),
    windowSide_small hζ (1000 * ζ / ς)] with R hR hϱ hl hlϱ hϱs
  intro q kc hq hqR _ hkc2 L p _ _ hqL hkc hp S_O hS Q hQ f
  have hR0 : 0 < R := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqR' : R ≤ ζ * q := by
    rw [le_div_iff₀ hR0, inv_mul_le_iff₀ hζ] at hqR
    exact hqR
  have htop : 1000 * topRadius ς ζ R ≤ ς * q := by
    unfold topRadius
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1000)]
    refine max_le ?_ ?_
    · have h1 : 1000 * ζ * (windowSide ζ R : ℝ) ≤ ς * R := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hς] at hϱs
        linarith
      have h2 : ς * R ≤ ς * (ζ * q) := mul_le_mul_of_nonneg_left hqR' hς.le
      have h3 : ζ * (1000 * (windowSide ζ R : ℝ)) ≤ ζ * (ς * q) := by linarith
      exact le_of_mul_le_mul_left h3 hζ
    · have h1 : 1000 * (ζ * R) ≤ q := by
        have h2 : ζ * R ≤ ζ * (ζ * q) := mul_le_mul_of_nonneg_left hqR' hζ.le
        have h3 : ζ * (ζ * q) ≤ 1 / 100 * (1 / 100 * q) :=
          mul_le_mul hζ1 (mul_le_mul_of_nonneg_right hζ1 hq0.le) (by positivity) (by norm_num)
        linarith
      calc 1000 * (ς * ζ * R) = ς * (1000 * (ζ * R)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hς.le
  have hl' : 2 ≤ smallCellSide2D R := by exact_mod_cast hl
  have h4 : 4 ≤ windowSide ζ R := by
    have : (4 : ℝ) ≤ (windowSide ζ R : ℝ) := by linarith
    exact_mod_cast this
  have h2C : 2 * winC ≤ (windowSide ζ R : ℝ) ^ 2 := by nlinarith
  have hmain := angle_mean_le hq hp hqL hS hQ hς hς1 hkc hkc2 hl' hlϱ h4 h2C htop f
  refine hmain.trans ?_
  have hK0 := Crude.kinetic_nonneg .d2 (Absorb.fiveCube .d2 L q Q) f
  have hN0 := Crude.occupation_nonneg .d2 (Absorb.fiveCube .d2 L q Q) f
  have hcol := collect (A := 18000 * winC) (B := priceConst winC * Crude.sigmaConst .d2)
    (ς := ς) (ζ := ζ) (R := R) (q := q) (top := topRadius ς ζ R)
    (a := 1 / ((smallCellSide2D R : ℝ) ^ 2 * (windowSide ζ R : ℝ)))
    (e₁ := |(windowSide ζ R : ℝ) / R|) (e₂ := Real.sqrt (hopErr R)) (by positivity)
    (by positivity) hς hR0 hq0 hK0 hN0 hζ.le (abs_nonneg _) (Real.sqrt_nonneg _)
    (by rw [mul_one_div]; exact hole_factor_le hζ (by linarith) hR) ?_
  · refine le_trans (le_of_eq ?_) hcol
    rw [mul_one_div]
  · have h1 : |(windowSide ζ R : ℝ) / R| * R = (windowSide ζ R : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      field_simp
    rw [add_mul, h1]
    have h2 : 0 ≤ ζ * R := by positivity
    have h3 : (0 : ℝ) ≤ (windowSide ζ R : ℝ) := Nat.cast_nonneg _
    refine max_le (by linarith) ?_
    nlinarith

end SquareTJ.CrudeAngle
