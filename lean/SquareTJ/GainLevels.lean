-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainDeviation
public import SquareTJ.GainScales
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


open Filter Topology

def levels (l : ℕ) := Nat.clog 2 (4*l)
def lineTol (r : ℝ) := (Real.log r)⁻¹ ^ 4

lemma level_bounds {l : ℕ} (hl : 8 ≤ l) :
    4*l ≤ 2^levels l ∧ 2^levels l ≤ 16*l ∧ 2*l ≤ 2^(levels l-1) ∧
    (levels l:ℝ) ≤ 2 / Real.log 2 * Real.log l := by
  have h1 : 1 < 4*l := by omega
  have hc : 0 < levels l := Nat.clog_pos (by norm_num) h1
  have ht : 4*l ≤ 2^levels l := Nat.le_pow_clog (by norm_num) _
  have he : 2^levels l = 2*2^(levels l-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hc]
  have h4 : 2^(levels l-1) < 4*l := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
  refine ⟨ht,by omega,by omega,?_⟩
  have hsq : 2^levels l ≤ l^2 := by nlinarith
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_le_log (show (0:ℝ) < 2^levels l by positivity)
    (by exact_mod_cast hsq : (2:ℝ)^levels l ≤ (l:ℝ)^2)
  rw [Real.log_pow,Real.log_pow] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ h2]
  exact_mod_cast h

lemma logarithm_ratio {l : ℝ} (hl : 1 < l) :
    wallK l ^ 2 / lineTol l = (Real.log l)⁻¹ ^ 2 := by
  have h := Real.log_pos hl
  unfold wallK lineTol
  field_simp

lemma inv_log_pow {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun r : ℝ => (Real.log r)⁻¹ ^ m) atTop (𝓝 0) := by
  have h := Real.tendsto_log_atTop.inv_tendsto_atTop.pow m
  rw [zero_pow hm] at h
  exact h

lemma bad_fraction :
    Tendsto (fun l : ℝ => wallK l ^ 2 / lineTol l + wallK l + 1/l) atTop (𝓝 0) := by
  have h := ((inv_log_pow (by decide : 2 ≠ 0)).add
    (inv_log_pow (by decide : 3 ≠ 0))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simp only [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with l hl
  rw [logarithm_ratio hl,one_div]
  rfl

lemma many_lines (b : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ L : ℕ, 2*l ≤ L →
    ManyLines b l (levels l) (lineTol l) (wallK l) L ∧ lineTol l ≤ 1/2 ∧
      4*lineTol l*l ≤ ((2^(levels l-1):ℕ):ℝ) ∧ 1 ≤ 3 * wallK l^2 * l^2 := by
  have h := bad_fraction.const_mul (C_line b)
  have h2 := log_power_small (show (0:ℝ) < 1 by norm_num) 3
  rw [mul_zero] at h
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 8,
    (h.comp hn).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (h2.comp hn).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 2)] with l hl hf he hg
  intro L hL
  obtain ⟨hl1,hl2,hl3,_⟩ := level_bounds hl
  have hg' : (2:ℝ) ≤ Real.log l := hg
  have hg0 : 0 < Real.log l := by linarith
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have ht : lineTol l ≤ 1/2 := by
    unfold lineTol
    rw [inv_pow,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (2:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hg' 4))
  refine ⟨⟨by omega,hL,hl1,hl2,by unfold wallK; positivity,?_,by unfold lineTol; positivity,hf.le⟩,ht,?_,?_⟩
  · unfold wallK
    rw [inv_pow,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (4:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hg' 3))
  · have h3 : (2:ℝ) * l ≤ ((2^(levels l-1):ℕ):ℝ) := by exact_mod_cast hl3
    exact le_trans (by nlinarith : 4*lineTol l*l ≤ 2*(l:ℝ)) h3
  · have he' : Real.log l ^ 3 / (l:ℝ)^((1:ℝ)) < 1 := he
    rw [Real.rpow_one, div_lt_one hlr] at he'
    have h4 : 1 ≤ wallK l * l := by
      unfold wallK
      rw [inv_pow, inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
      exact he'.le
    nlinarith [one_le_pow₀ h4 (n := 2)]

end SquareTJ.Large31
