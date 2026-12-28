-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Defs
import Mathlib

/-!
# The scales of Proposition 5.5 for large `R` (`SquareTJ.Crude55Scales`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open Filter Topology
open SquareTJ SquareTJ.Statements2D

lemma windowSide_lower {ζ R : ℝ} (hζ : 0 < ζ) (hR : 0 ≤ R) :
    R / ζ ≤ (windowSide ζ R : ℝ) ^ 2 := by
  have h0 : 0 ≤ R / ζ := div_nonneg hR hζ.le
  have h1 : (R / ζ) ^ ((1 : ℝ) / 2) ≤ (windowSide ζ R : ℝ) := Nat.le_ceil _
  calc R / ζ = ((R / ζ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0]
    _ ≤ (windowSide ζ R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2

lemma windowSide_le {ζ R : ℝ} (h : 1 ≤ R / ζ) :
    (windowSide ζ R : ℝ) ≤ 2 * (R / ζ) ^ ((1 : ℝ) / 2) := by
  have h0 : 0 ≤ R / ζ := by linarith
  have h1 : 1 ≤ (R / ζ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow h (by norm_num)
  have h2 : (windowSide ζ R : ℝ) < (R / ζ) ^ ((1 : ℝ) / 2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

lemma windowSide_upper {ζ R : ℝ} (h : 1 ≤ R / ζ) :
    (windowSide ζ R : ℝ) ^ 2 ≤ 4 * (R / ζ) := by
  have h0 : 0 ≤ R / ζ := by linarith
  calc (windowSide ζ R : ℝ) ^ 2 ≤ (2 * (R / ζ) ^ ((1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (windowSide_le h) 2
    _ = 4 * (R / ζ) := by rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt h0]; norm_num

/-- The large cells have the side `20 ϱ`. -/
lemma largeCellSide2D_eq (R c₀ w : ℝ) :
    largeCellSide2D R c₀ w = 20 * windowSide (c₀ / w) R := by
  unfold largeCellSide2D windowSide
  rw [Real.sqrt_eq_rpow, div_div_eq_mul_div, mul_comm w R]

lemma tendsto_smallCellSide : Tendsto (fun R : ℝ => (smallCellSide2D R : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 20 by norm_num))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [smallCellSide2D_eq_ceil_rpow hR]
  exact Nat.le_ceil _

lemma smallCellSide_bounds {R : ℝ} (hR : 1 ≤ R) :
    R ^ ((9 : ℝ) / 20) ≤ (smallCellSide2D R : ℝ) ∧
      (smallCellSide2D R : ℝ) ≤ 2 * R ^ ((9 : ℝ) / 20) := by
  have h0 : 0 ≤ R := by linarith
  have h1 : 1 ≤ R ^ ((9 : ℝ) / 20) := Real.one_le_rpow hR (by norm_num)
  rw [smallCellSide2D_eq_ceil_rpow h0]
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (show 0 ≤ R ^ ((9 : ℝ) / 20) by positivity)]⟩

/-- The error of the small cells in term (ii). -/
def hopErr (R : ℝ) : ℝ :=
  (smallCellSide2D R : ℝ) ^ 2 / R + R / (smallCellSide2D R : ℝ) ^ 4

lemma hopErr_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ hopErr R := by
  unfold hopErr
  positivity

lemma tendsto_hopErr : Tendsto hopErr atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => R ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun R : ℝ => R ^ (-(4 / 5 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 : Tendsto (fun R : ℝ => 4 * R ^ (-(1 / 10 : ℝ)) + R ^ (-(4 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa using (h1.const_mul 4).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using hopErr_nonneg hR
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    obtain ⟨hlo, hhi⟩ := smallCellSide_bounds hR
    have hp : 0 < R ^ ((9 : ℝ) / 20) := by positivity
    have ha : (smallCellSide2D R : ℝ) ^ 2 / R ≤ 4 * R ^ (-(1 / 10 : ℝ)) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
      have he : (2 * R ^ ((9 : ℝ) / 20)) ^ 2 = 4 * R ^ (-(1 / 10 : ℝ)) * R := by
        rw [mul_pow, ← Real.rpow_mul_natCast hR0.le, mul_assoc, ← Real.rpow_add_one hR0.ne']
        norm_num
      rw [div_le_iff₀ hR0]
      exact h.trans he.le
    have hb : R / (smallCellSide2D R : ℝ) ^ 4 ≤ R ^ (-(4 / 5 : ℝ)) := by
      have h := pow_le_pow_left₀ hp.le hlo 4
      have he : (R ^ ((9 : ℝ) / 20)) ^ 4 * R ^ (-(4 / 5 : ℝ)) = R := by
        rw [← Real.rpow_mul_natCast hR0.le, ← Real.rpow_add hR0]
        norm_num
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h)]
      calc R = (R ^ ((9 : ℝ) / 20)) ^ 4 * R ^ (-(4 / 5 : ℝ)) := he.symm
        _ ≤ (smallCellSide2D R : ℝ) ^ 4 * R ^ (-(4 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ = R ^ (-(4 / 5 : ℝ)) * (smallCellSide2D R : ℝ) ^ 4 := mul_comm _ _
    exact add_le_add ha hb

lemma tendsto_windowSide {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun R : ℝ => (windowSide ζ R : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun R => Nat.le_ceil _) ?_
  exact (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    (tendsto_id.atTop_div_const hζ)

lemma windowSide_small {ζ : ℝ} (hζ : 0 < ζ) (M : ℝ) :
    ∀ᶠ R : ℝ in atTop, M * (windowSide ζ R : ℝ) ≤ R := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ζ,
    eventually_ge_atTop (4 * M ^ 2 / ζ)] with R h1 h2 h3
  have hR0 : 0 < R := by linarith
  have h := windowSide_upper (ζ := ζ) (R := R) ((one_le_div hζ).mpr h2)
  refine le_of_sq_le_sq ?_ hR0.le
  calc (M * (windowSide ζ R : ℝ)) ^ 2 = M ^ 2 * (windowSide ζ R : ℝ) ^ 2 := by ring
    _ ≤ M ^ 2 * (4 * (R / ζ)) := mul_le_mul_of_nonneg_left h (sq_nonneg M)
    _ = 4 * M ^ 2 / ζ * R := by ring
    _ ≤ R * R := mul_le_mul_of_nonneg_right h3 hR0.le
    _ = R ^ 2 := by ring

lemma small_le_window {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∀ᶠ R : ℝ in atTop, smallCellSide2D R ≤ windowSide ζ R := by
  have h1 : Tendsto (fun R : ℝ => R ^ ((1 : ℝ) / 20)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h1.eventually_ge_atTop 2] with R hR h2
  have hR0 : 0 < R := by linarith
  have ha : (smallCellSide2D R : ℝ) ≤ (windowSide ζ R : ℝ) := by
    calc (smallCellSide2D R : ℝ) ≤ 2 * R ^ ((9 : ℝ) / 20) := (smallCellSide_bounds hR).2
      _ ≤ R ^ ((1 : ℝ) / 20) * R ^ ((9 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = R ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hR0]; norm_num
      _ ≤ (R / ζ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hR0.le ((le_div_iff₀ hζ).mpr (by nlinarith)) (by norm_num)
      _ ≤ (windowSide ζ R : ℝ) := Nat.le_ceil _
  exact_mod_cast ha

/-- The side of the large cells lies in the window of Theorem 3.1 with `c₁ = 1/10`. -/
lemma large_in_window {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∀ᶠ R : ℝ in atTop, R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ ((20 * windowSide ζ R : ℕ) : ℝ) ∧
      ((20 * windowSide ζ R : ℕ) : ℝ) ≤ R ^ (1 - (1 : ℝ) / 10) := by
  have h1 : Tendsto (fun R : ℝ => R ^ ((2 : ℝ) / 5)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    h1.eventually_ge_atTop (40 * (1 / ζ) ^ ((1 : ℝ) / 2))] with R hR h2
  have hR0 : 0 < R := by linarith
  have hge : 1 ≤ R / ζ := (one_le_div hζ).mpr (hζ1.trans hR)
  push_cast
  constructor
  · calc R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ R ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      _ ≤ (R / ζ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hR0.le ((le_div_iff₀ hζ).mpr (by nlinarith)) (by norm_num)
      _ ≤ (windowSide ζ R : ℝ) := Nat.le_ceil _
      _ ≤ 20 * (windowSide ζ R : ℝ) := by
          linarith [(Nat.cast_nonneg (windowSide ζ R) : (0 : ℝ) ≤ _)]
  · calc 20 * (windowSide ζ R : ℝ) ≤ 20 * (2 * (R / ζ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (windowSide_le hge) (by norm_num)
      _ = 40 * (1 / ζ) ^ ((1 : ℝ) / 2) * R ^ ((1 : ℝ) / 2) := by
          rw [show R / ζ = 1 / ζ * R by ring, Real.mul_rpow (by positivity) hR0.le]
          ring
      _ ≤ R ^ ((2 : ℝ) / 5) * R ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = R ^ (1 - (1 : ℝ) / 10) := by rw [← Real.rpow_add hR0]; norm_num

end SquareTJ.Crude55
