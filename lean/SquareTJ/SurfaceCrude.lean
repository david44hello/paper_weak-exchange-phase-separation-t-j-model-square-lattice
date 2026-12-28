-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.SurfaceTexture
public import SquareTJ.SurfaceHop
import Mathlib

/-!
# Proposition 5.5 (`h:prop:crude2`): the final arithmetic step only

Proved here: `prop_5_5_assembly`, one inequality between real numbers. No state or surface occurs.

Hypotheses, as inequalities between real numbers:
* `h1`: the bound for (i), which the paper gets from Lemmas 5.1 and 5.3,
* `h2`: the bound for (ii), from Lemma 5.4 and Proposition 4.1,
* `h3`: the bound for (iii),
* `h55`: the bound `(5.6)` for the remainder `𝒳`, from Theorem 3.1.

Missing: Proposition 5.5. Its statement for states is `Statements2D.Prop_5_5_Physical`. It is
derived there only from its version for complex wave functions, which is not proved either. No
theorem of this repository uses it.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.SurfaceCrude

open scoped BigOperators

/-- **Final arithmetic step of Proposition 5.5 (`h:prop:crude2`)**, for real numbers only.
The bounds (i), (ii), (iii) and `(5.6)` are hypotheses. Given `s₁ ≥ ζ⁻¹` (`0 < ζ ≤ 1`), `c_X > 0`, `C_0 ≥ 1`, `ε_R ≥ 0`, `K_{5Q}, n_{5Q} ≥ 0`, `D_Q : ℝ`,
and the three surface-error pieces `q_i, q_ii, q_iii` satisfying:
* (i) `R² q_i ≤ (C_0 / s₁) * (ζ + ε_R) * (K_{5Q} + n_{5Q})`,
* (ii) `R² q_ii ≤ (C_0 / s₁) * ((ζ + ε_R) * (K_{5Q} + n_{5Q}) + ζ⁻¹ * (R² X_mean + ζ² * (K_{5Q} + n_{5Q}) + s₁⁻² * n_{5Q}))`,
* (iii) `R² q_iii ≤ (C_0 / s₁) * ε_R * (K_{5Q} + n_{5Q})`,
* `(5.6)`: `c_X * R² X_mean ≤ D_Q + C_0 * ζ² * (K_{5Q} + n_{5Q})`,
we get:
`R² (q_i + q_ii + q_iii) ≤ (5 * C_0 * (1 + C_0 / c_X) / s₁) * ((ζ + ε_R) * (K_{5Q} + n_{5Q}) + ζ⁻¹ * max 0 D_Q)`. -/
theorem prop_5_5_assembly
    {s₁ ζ ε_R c_X C_0 R K5Q n5Q DQ X_mean qi qii qiii : ℝ}
    (hs₁ : ζ⁻¹ ≤ s₁) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε_R)
    (hcX : 0 < c_X) (hC0 : 1 ≤ C_0) (hK : 0 ≤ K5Q) (hn : 0 ≤ n5Q)
    (h1 : R ^ 2 * qi ≤ (C_0 / s₁) * (ζ + ε_R) * (K5Q + n5Q))
    (h2 : R ^ 2 * qii ≤ (C_0 / s₁) * ((ζ + ε_R) * (K5Q + n5Q) +
      ζ⁻¹ * (R ^ 2 * X_mean + ζ ^ 2 * (K5Q + n5Q) + s₁⁻¹ ^ 2 * n5Q)))
    (h3 : R ^ 2 * qiii ≤ (C_0 / s₁) * ε_R * (K5Q + n5Q))
    (h55 : c_X * (R ^ 2 * X_mean) ≤ DQ + C_0 * ζ ^ 2 * (K5Q + n5Q)) :
    R ^ 2 * (qi + qii + qiii) ≤
      ((5 * C_0 * (1 + C_0 / c_X)) / s₁) *
        ((ζ + ε_R) * (K5Q + n5Q) + ζ⁻¹ * max 0 DQ) := by
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (inv_pos.mpr hζ0) hs₁
  have hX_le : R ^ 2 * X_mean ≤ (1 / c_X) * max 0 DQ + (C_0 / c_X) * ζ ^ 2 * (K5Q + n5Q) := by
    have hDQ : DQ ≤ max 0 DQ := le_max_right 0 DQ
    have h1' : c_X * (R ^ 2 * X_mean) ≤ max 0 DQ + C_0 * ζ ^ 2 * (K5Q + n5Q) := by linarith
    have hdiv := (le_div_iff₀' hcX).mpr h1'
    have hrw : (max 0 DQ + C_0 * ζ ^ 2 * (K5Q + n5Q)) / c_X =
        (1 / c_X) * max 0 DQ + (C_0 / c_X) * ζ ^ 2 * (K5Q + n5Q) := by field_simp [hcX.ne']
    linarith
  have hs1_sq : s₁⁻¹ ^ 2 ≤ ζ ^ 2 := by
    have hinv : s₁⁻¹ ≤ ζ := by
      have := inv_anti₀ (inv_pos.mpr hζ0) hs₁
      rwa [inv_inv] at this
    exact pow_le_pow_left₀ (by positivity) hinv 2
  have hterm_n : s₁⁻¹ ^ 2 * n5Q ≤ ζ ^ 2 * (K5Q + n5Q) := by
    calc s₁⁻¹ ^ 2 * n5Q ≤ ζ ^ 2 * n5Q := mul_le_mul_of_nonneg_right hs1_sq hn
      _ ≤ ζ ^ 2 * (K5Q + n5Q) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ζ)
  have hζ_mul : ζ⁻¹ * ζ ^ 2 = ζ := by field_simp [hζ0.ne']
  have hinner : ζ⁻¹ * (R ^ 2 * X_mean + ζ ^ 2 * (K5Q + n5Q) + s₁⁻¹ ^ 2 * n5Q) ≤
      (1 / c_X) * (ζ⁻¹ * max 0 DQ) + (2 + C_0 / c_X) * ζ * (K5Q + n5Q) := by
    have hsum : R ^ 2 * X_mean + ζ ^ 2 * (K5Q + n5Q) + s₁⁻¹ ^ 2 * n5Q ≤
        (1 / c_X) * max 0 DQ + (2 + C_0 / c_X) * ζ ^ 2 * (K5Q + n5Q) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hζ0.le)
    have hrw : ζ⁻¹ * ((1 / c_X) * max 0 DQ + (2 + C_0 / c_X) * ζ ^ 2 * (K5Q + n5Q)) =
        (1 / c_X) * (ζ⁻¹ * max 0 DQ) + (2 + C_0 / c_X) * (ζ⁻¹ * ζ ^ 2) * (K5Q + n5Q) := by ring
    rw [hrw, hζ_mul] at hm
    exact hm
  have h2' : R ^ 2 * qii ≤
      (C_0 / s₁) * ((ζ + ε_R) * (K5Q + n5Q) +
        (1 / c_X) * (ζ⁻¹ * max 0 DQ) + (2 + C_0 / c_X) * (ζ + ε_R) * (K5Q + n5Q)) := by
    have hζ_le : ζ * (K5Q + n5Q) ≤ (ζ + ε_R) * (K5Q + n5Q) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hK hn)
    have hmul : (2 + C_0 / c_X) * ζ * (K5Q + n5Q) ≤ (2 + C_0 / c_X) * (ζ + ε_R) * (K5Q + n5Q) := by
      have hm := mul_le_mul_of_nonneg_left hζ_le (show 0 ≤ 2 + C_0 / c_X by positivity)
      linarith
    have hstep := mul_le_mul_of_nonneg_left (show (ζ + ε_R) * (K5Q + n5Q) +
        ζ⁻¹ * (R ^ 2 * X_mean + ζ ^ 2 * (K5Q + n5Q) + s₁⁻¹ ^ 2 * n5Q) ≤
        (ζ + ε_R) * (K5Q + n5Q) + (1 / c_X) * (ζ⁻¹ * max 0 DQ) +
        (2 + C_0 / c_X) * (ζ + ε_R) * (K5Q + n5Q) by linarith) (show 0 ≤ C_0 / s₁ by positivity)
    exact h2.trans hstep
  have h3' : R ^ 2 * qiii ≤ (C_0 / s₁) * (ζ + ε_R) * (K5Q + n5Q) := by
    refine h3.trans ?_
    have hle : ε_R ≤ ζ + ε_R := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by positivity)) (add_nonneg hK hn)
  have htot : R ^ 2 * (qi + qii + qiii) ≤
      (C_0 / s₁) * ((5 + C_0 / c_X) * ((ζ + ε_R) * (K5Q + n5Q)) +
        (1 / c_X) * (ζ⁻¹ * max 0 DQ)) := by
    have hadd : R ^ 2 * (qi + qii + qiii) = R ^ 2 * qi + R ^ 2 * qii + R ^ 2 * qiii := by ring
    linarith [h1, h2', h3', hadd]
  have hcoeffA : 5 + C_0 / c_X ≤ 5 * (1 + C_0 / c_X) := by
    have : 0 ≤ C_0 / c_X := by positivity
    linarith
  have hcoeffB : 1 / c_X ≤ 5 * (1 + C_0 / c_X) := by
    have h1 : 1 / c_X ≤ C_0 / c_X := div_le_div_of_nonneg_right hC0 hcX.le
    have h2 : 0 ≤ C_0 / c_X := by positivity
    linarith
  have htermA : (5 + C_0 / c_X) * ((ζ + ε_R) * (K5Q + n5Q)) ≤
      5 * (1 + C_0 / c_X) * ((ζ + ε_R) * (K5Q + n5Q)) :=
    mul_le_mul_of_nonneg_right hcoeffA (mul_nonneg (by linarith) (add_nonneg hK hn))
  have htermB : (1 / c_X) * (ζ⁻¹ * max 0 DQ) ≤
      5 * (1 + C_0 / c_X) * (ζ⁻¹ * max 0 DQ) :=
    mul_le_mul_of_nonneg_right hcoeffB (mul_nonneg (inv_nonneg.mpr hζ0.le) (le_max_left 0 DQ))
  have hstep := mul_le_mul_of_nonneg_left (add_le_add htermA htermB) (show 0 ≤ C_0 / s₁ by positivity)
  refine htot.trans (hstep.trans (le_of_eq ?_))
  ring

end SquareTJ.SurfaceCrude
