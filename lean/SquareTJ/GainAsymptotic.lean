-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainLevels
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open Filter Topology

def weakRate (l : ℝ) :=
  wallK l^2 + (1/l)^2 + (wallK l^2 / lineTol l + wallK l) + lineTol l^2

def energyRate (δ : ℝ) (l : ℕ) :=
  wallK l^2 / lineTol l + wallK l + 1/(l:ℝ) + lineTol l*(levels l:ℝ)^2/δ

lemma weak_rate_zero : Tendsto weakRate atTop (𝓝 0) := by
  have hk : Tendsto wallK atTop (𝓝 0) := inv_log_pow (by decide : 3 ≠ 0)
  have ht : Tendsto lineTol atTop (𝓝 0) := inv_log_pow (by decide : 4 ≠ 0)
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have he := (((hk.pow 2).add (hi.pow 2)).add
    ((inv_log_pow (by decide : 2 ≠ 0)).add hk)).add (ht.pow 2)
  norm_num at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with l hl
  unfold weakRate
  rw [logarithm_ratio hl,one_div]
  simp only [inv_pow]

lemma level_rate_zero :
    Tendsto (fun l : ℕ => lineTol l*(levels l:ℝ)^2) atTop (𝓝 0) := by
  have ht := ((inv_log_pow (by decide : 2 ≠ 0)).const_mul ((2 / Real.log 2)^2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards with l
    unfold lineTol
    positivity
  filter_upwards [eventually_ge_atTop 8] with l hl
  have hl' : (1:ℝ) < l := by exact_mod_cast (by omega : 1 < l)
  have hh := Real.log_pos hl'
  have hu := (level_bounds hl).2.2.2
  calc _ ≤ lineTol l*(2 / Real.log 2 * Real.log l)^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
          (by unfold lineTol; positivity)
    _ = (2 / Real.log 2)^2 * (Real.log l)⁻¹ ^ 2 := by
      unfold lineTol
      rw [mul_pow]
      field_simp

lemma energy_rate_zero (δ : ℝ) : Tendsto (energyRate δ) atTop (𝓝 0) := by
  have ht := (bad_fraction.comp (tendsto_natCast_atTop_atTop (R := ℝ))).add
    (level_rate_zero.div_const δ)
  rw [zero_div,zero_add] at ht
  exact ht

lemma hole_scales {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) (A : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ l : ℝ, R^((1:ℝ)/3+c) ≤ l → A*R^2 ≤ ε*l^6 := by
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 6*c by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop (A/ε))]
    with R hr hh
  intro l hl
  have hR : 0 < R := by linarith
  have h : A ≤ ε*R^(6*c) := by rw [mul_comm,← div_le_iff₀ he]; exact hh
  calc _ ≤ ε*R^(6*c)*R^2 := by gcongr
    _ = ε*(R^((1:ℝ)/3+c))^6 := by
      rw [mul_assoc,← Real.rpow_natCast R 2,← Real.rpow_add hR,← Real.rpow_mul_natCast hR.le]
      push_cast; ring_nf
    _ ≤ _ := by gcongr

end SquareTJ.Large31
