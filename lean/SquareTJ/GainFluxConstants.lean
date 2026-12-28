-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainAsymptotic
public import SquareTJ.Large31FluxLines
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open Filter Topology

/-- Constants from the individual estimates in the two planar directions. -/
structure FluxConstants where
  gap : ℝ
  full : ℝ
  point : ℝ
  mean : ℝ
  weight : ℝ
  dip : ℝ
  ampl : ℝ
  flip : ℝ
  sing : ℝ
  bond : ℝ
  pair : ℝ
  noise : ℝ
  shift : ℝ
  broad : ℝ
  step : ℝ

namespace FluxConstants

variable (C : FluxConstants)

/-- The arguments i, u, v, w, z represent 1/l, t*K^2, K^2/l, t*K, K/l. -/
def kineticPart (b d k t θ ε i u v w z : ℝ) :=
  let η := d/32
  2*(1+d⁻¹)*k^2 * (24*C.ampl*t^2 + 120*C.pair + 18*C.broad*(k^2+i^2)) +
  (1+6*d) * (
    (16/η*C.gap*(u+72*v) +
      16/η * (144*C.full*(w+72*z)+64*C.mean*k+64*ε*C.weight+2*C.dip*i^2) +
      2*θ/η * (2*C.flip*(t+72*i)^2+2*C.point)) +
    1/η * (8*C.flip*(t+72*i)^2 +
      20*((C.sing+2*C.shift)*(k^2+i^2)+2*C.dip*i+2*b^2*i^2) +
      24*k^2*(8*C.ampl*t^2+18*C.pair) + 24*C.noise*i^2 +
      36*((2*C.noise+C.bond)*i^2+C.step*i^4)))

def holePart (d k : ℝ) :=
  let η := d/32
  2*(1+d⁻¹)*k^2*(18*C.broad) +
    (1+6*d) * (16/η*64 + 1/η*(20*(C.sing+2*C.shift)+36*C.bond))

/-- The cutoff for discarding a line and its enlargement for the flux. -/
def fraction (b l : ℕ) :=
  cLine b * (wallK l^2 / lineTol l + wallK l + 1/(l:ℝ))

def loss (b l : ℕ) :=
  fraction b l + 4 * min (lineTol l) (1/32) + (4*(b:ℝ)+290)/(l:ℝ)

def rate (b : ℕ) (d : ℝ) (l : ℕ) :=
  C.kineticPart (4*(b:ℝ)+3) d (wallK l) (lineTol l) (fraction b l) (loss b l)
    (1/l) (lineTol l*(levels l:ℝ)^2) ((levels l:ℝ)^2/l)
    (lineTol l*(levels l:ℝ)) ((levels l:ℝ)/l)

lemma zero_input (b d : ℝ) : C.kineticPart b d 0 0 0 0 0 0 0 0 0 = 0 := by
  simp [kineticPart]

lemma level_ratio : Tendsto (fun l : ℕ => (levels l:ℝ)^2 / l) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := ((log_power_small (show (0:ℝ) < 1 by norm_num) 2).const_mul
    ((2 / Real.log 2)^2)).comp hn
  rw [mul_zero] at h
  refine squeeze_zero' (Filter.Eventually.of_forall fun l => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 8] with l hl
  have hu := (level_bounds hl).2.2.2
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
    (Nat.cast_nonneg _)).trans_eq (by simp only [Function.comp_apply, Real.rpow_one,mul_pow,mul_div_assoc])

lemma shorter_ratios :
    Tendsto (fun l : ℕ => (levels l:ℝ)/l) atTop (𝓝 0) ∧
    Tendsto (fun l : ℕ => lineTol l * (levels l:ℝ)) atTop (𝓝 0) := by
  have h (l : ℕ) : (levels l:ℝ) ≤ (levels l:ℝ)^2 := by exact_mod_cast (by nlinarith : levels l ≤ levels l^2)
  exact ⟨squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun l => div_le_div_of_nonneg_right (h l) (Nat.cast_nonneg l)) level_ratio,
    squeeze_zero' (Filter.Eventually.of_forall fun _ => by unfold lineTol; positivity)
      (Filter.Eventually.of_forall fun l => mul_le_mul_of_nonneg_left (h l) (by unfold lineTol; positivity))
      level_rate_zero⟩

lemma rate_zero (b : ℕ) (d : ℝ) : Tendsto (C.rate b d) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hk : Tendsto (fun l : ℕ => wallK l) atTop (𝓝 0) := (inv_log_pow (by decide : 3 ≠ 0)).comp hn
  have ht : Tendsto (fun l : ℕ => lineTol l) atTop (𝓝 0) := (inv_log_pow (by decide : 4 ≠ 0)).comp hn
  have hi : Tendsto (fun l : ℕ => 1/(l:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hn
  have hf : Tendsto (fraction b) atTop (𝓝 0) := by
    have h := (bad_fraction.comp hn).const_mul (cLine b)
    rw [mul_zero] at h
    exact h
  have he : Tendsto (loss b) atTop (𝓝 0) := by
    have h := (hf.add ((ht.min (tendsto_const_nhds (x := (1:ℝ)/32))).const_mul 4)).add
      (hi.const_mul (4*(b:ℝ)+290))
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1/32),mul_zero,mul_zero,zero_add,zero_add] at h
    unfold loss
    simpa only [show ∀ r s : ℝ, r * (1/s) = r/s from fun _ _ => by ring] using h
  obtain ⟨hz,hw⟩ := shorter_ratios
  have hu := level_rate_zero
  have hv := level_ratio
  rw [← C.zero_input (4*(b:ℝ)+3) d]
  unfold rate kineticPart
  dsimp only
  -- Continuity in the nine real scale parameters, including their zero limits.
  repeat' first
    | exact tendsto_const_nhds
    | exact hu
    | exact hv
    | exact hw
    | exact hz
    | exact hk
    | exact ht
    | exact hi
    | exact he
    | exact hf
    | apply Tendsto.add
    | apply Tendsto.mul
    | apply Tendsto.div_const
    | apply Tendsto.pow

end FluxConstants

end SquareTJ.Large31
