-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainJumpGoal
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open Filter Topology

def fluxRate (l : ℕ) :=
  lineTol l*(levels l:ℝ)^2 + lineTol l^2 + wallK l^2/lineTol l +
    Real.sqrt (wallK l) + 1/(l:ℝ)

lemma flux_rate_zero : Tendsto fluxRate atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hk : Tendsto wallK atTop (𝓝 0) := inv_log_pow (by decide : 3 ≠ 0)
  have ht : Tendsto lineTol atTop (𝓝 0) := inv_log_pow (by decide : 4 ≠ 0)
  have hr : Tendsto (fun l : ℝ => wallK l^2/lineTol l) atTop (𝓝 0) := by
    refine (inv_log_pow (by decide : 2 ≠ 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with l hl
    exact (logarithm_ratio hl).symm
  have hu := (((level_rate_zero.add ((ht.comp hn).pow 2)).add (hr.comp hn)).add
    ((hk.comp hn).sqrt)).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hn)
  rw [Real.sqrt_zero,zero_pow two_ne_zero,zero_add,zero_add,zero_add,zero_add] at hu
  unfold fluxRate
  simpa only [Function.comp_def,one_div] using hu

lemma flux_parameters (b : ℕ) (D : ℝ) {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ l : ℕ in atTop, 5 ≤ l ∧ 4*l ≤ 2^levels l ∧ 2^levels l ≤ 16*l ∧
    0 < wallK l ∧ wallK l ≤ 1/8 ∧ 0 < lineTol l ∧
    4*(lineTol l*l+4*b) ≤ (2:ℝ)^(levels l-1) ∧ 1 ≤ 3*wallK l^2*l^2 ∧
    1 ≤ wallK l*l^2 ∧ D*(wallK l^2/lineTol l + wallK l + 1/(l:ℝ)) ≤ η/16 ∧
    D/η * fluxRate l ≤ δ := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := (bad_fraction.comp hn).const_mul D
  have hf := flux_rate_zero.const_mul (D/η)
  rw [mul_zero] at ht hf
  filter_upwards [many_lines b,eventually_ge_atTop (16*b+8),
    (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 2),
    ht.eventually (gt_mem_nhds (show 0 < η/16 by positivity)),hf.eventually (gt_mem_nhds hd)]
    with l hm hl hg ht' hf'
  obtain ⟨h,_,_,h3⟩ := hm (2*l) le_rfl
  have hg' : (2:ℝ) ≤ Real.log l := hg
  have h0 : 0 < Real.log l := by linarith
  have hk : wallK l ≤ 1/8 := by
    unfold wallK
    rw [inv_pow,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hg' 3))
  refine ⟨h.big,h.dyadic,h.top,h.pos,hk,h.good,?_,h3,?_,le_of_lt ht',le_of_lt hf'⟩
  · have htol : lineTol l ≤ 1/4 := by
      unfold lineTol
      rw [inv_pow,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        ((by norm_num : (4:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hg' 4))
    have hbl : 16*(b:ℝ)+8 ≤ l := by exact_mod_cast hl
    have hlev : 2*(l:ℝ) ≤ (2:ℝ)^(levels l-1) := by
      exact_mod_cast (level_bounds (by omega : 8 ≤ l)).2.2.1
    linarith only [hlev,hbl,mul_le_mul_of_nonneg_right htol (Nat.cast_nonneg l)]
  · have hkk : 3 * wallK l ^ 2 ≤ wallK l := by nlinarith [h.pos]
    exact h3.trans (mul_le_mul_of_nonneg_right hkk (sq_nonneg _))

end SquareTJ.Large31
