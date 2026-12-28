-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Joining2D
public import SquareTJ.Reduction2D
public import SquareTJ.Leaf2D
public import WeakExchange.ManyCollar
import Mathlib

/-!
# Proposition 7.3 (`prop:glue2`): arithmetic of the proof

Both theorems of this file are about real numbers. No state occurs.

Proved here:
1. `reference_state_fractions_small`: `C_w ν_b ≤ 1 / (2 w)` and `C_w ν_D ≤ 1 / (2 w)`, from an upper and
   a lower bound for the energy of the reference state.
2. `prop_7_3_glue2_of_joining2D`: the inequality of Proposition 7.3, from the one of Proposition 6.1.

Hypotheses of 1: both energy bounds, the bound `(7.2)`, and that the errors are small.
Hypotheses of 2: the inequality of Proposition 6.1 (`hprop61`), the three bounds for the reference
state, and the bound for the volume of the empty cells.

Missing: the proof of these hypotheses for states. For the regions of Section 8 it is in
`SquareTJ.GlueRef2D`, `SquareTJ.GlueHelpers2D` and `SquareTJ.GlueLaw2D`, where Theorem 3.1 and
Proposition 6.1 remain hypotheses.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Glue2D

open SquareTJ.Joining2D SquareTJ.Leaf2D WeakExchange
open scoped BigOperators

/-- **Smallness of the fractions of the reference state (proof of Proposition 7.3)**, for real numbers.
Hypotheses: the upper bound `G_Λ(Ψ) ≤ ε_L V`, the lower bound from the global reduction, the bound `(7.2)`
(`T_Q ≥ c_{η,w} γ_Q`, summed), and that `C₀ (δ + s₁⁻²) + ε_L` is small compared with `c_T / (w C_w)` and
`c_D / (w C_w)`. Conclusion: `C_w ν_b(Ψ) ≤ 1 / (2 w)` and `C_w ν_D(Ψ) ≤ 1 / (2 w)`. -/
theorem reference_state_fractions_small
    {w Cw c_T c_D C₀ δ s₁ ε_L V G_Psi T_Psi D_Psi sum_bad : ℝ}
    (hw : 0 < w) (hCw : 0 < Cw) (hcT : 0 < c_T) (hcD : 0 < c_D) (hC0 : 0 ≤ C₀)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hs₁ : 0 < s₁) (hV : 0 < V)
    (hT_nn : 0 ≤ T_Psi) (hD_nn : 0 ≤ D_Psi) (hbad_nn : 0 ≤ sum_bad)
    (hupper : G_Psi ≤ ε_L * V)
    (hlower : (1 - δ) * T_Psi + c_D * D_Psi - C₀ * (δ + s₁⁻¹ ^ 2) * V ≤ G_Psi)
    (hTQ : c_T * sum_bad ≤ T_Psi)
    (hsmall_b : C₀ * (δ + s₁⁻¹ ^ 2) + ε_L ≤ c_T / (4 * w * Cw))
    (hsmall_D : C₀ * (δ + s₁⁻¹ ^ 2) + ε_L ≤ c_D / (2 * w * Cw)) :
    Cw * (sum_bad / V) ≤ 1 / (2 * w) ∧ Cw * (D_Psi / V) ≤ 1 / (2 * w) := by
  have hcomb : (1 - δ) * T_Psi + c_D * D_Psi ≤ (C₀ * (δ + s₁⁻¹ ^ 2) + ε_L) * V := by
    linarith [hupper, hlower]
  have h1d : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
  have hT_le : (1 / 2 : ℝ) * T_Psi ≤ (C₀ * (δ + s₁⁻¹ ^ 2) + ε_L) * V := by
    have : 0 ≤ c_D * D_Psi := mul_nonneg hcD.le hD_nn
    nlinarith
  have hD_le : c_D * D_Psi ≤ (C₀ * (δ + s₁⁻¹ ^ 2) + ε_L) * V := by
    have : 0 ≤ (1 - δ) * T_Psi := mul_nonneg (by linarith) hT_nn
    linarith
  constructor
  · have hbad_le : sum_bad / V ≤ (2 * (C₀ * (δ + s₁⁻¹ ^ 2) + ε_L)) / c_T := by
      rw [div_le_div_iff₀ hV hcT]
      nlinarith [hTQ, hT_le]
    have hmul : Cw * (sum_bad / V) ≤ Cw * (2 * (C₀ * (δ + s₁⁻¹ ^ 2) + ε_L) / c_T) :=
      mul_le_mul_of_nonneg_left hbad_le hCw.le
    refine hmul.trans ?_
    have hstep : Cw * (2 * (C₀ * (δ + s₁⁻¹ ^ 2) + ε_L) / c_T) ≤
        Cw * (2 * (c_T / (4 * w * Cw)) / c_T) := by
      refine mul_le_mul_of_nonneg_left ?_ hCw.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall_b (by norm_num)) hcT.le
    refine hstep.trans (le_of_eq ?_)
    field_simp [hw.ne', hCw.ne', hcT.ne']
    ring
  · have hD_div : D_Psi / V ≤ (C₀ * (δ + s₁⁻¹ ^ 2) + ε_L) / c_D := by
      rw [div_le_div_iff₀ hV hcD]
      linarith [hD_le]
    have hmul : Cw * (D_Psi / V) ≤ Cw * ((C₀ * (δ + s₁⁻¹ ^ 2) + ε_L) / c_D) :=
      mul_le_mul_of_nonneg_left hD_div hCw.le
    refine hmul.trans ?_
    have hstep : Cw * ((C₀ * (δ + s₁⁻¹ ^ 2) + ε_L) / c_D) ≤
        Cw * ((c_D / (2 * w * Cw)) / c_D) := by
      refine mul_le_mul_of_nonneg_left ?_ hCw.le
      exact div_le_div_of_nonneg_right hsmall_D hcD.le
    refine hstep.trans (le_of_eq ?_)
    field_simp [hw.ne', hCw.ne', hcD.ne']

/-- **From Proposition 6.1 to Proposition 7.3 (`prop:glue2`)**, for real numbers.
Hypotheses: the inequality of Proposition 6.1 (`hprop61`), the bounds `ν_∅(Ψ) ≤ 16 b`,
`C_w ν_b(Ψ) ≤ 1/(2w)`, `C_w ν_D(Ψ) ≤ 1/(2w)` for the reference state, and
`∑_{Q ∈ Q_O} V_∅(Q) ≤ B b s₁² |∂O| + C_nb ∑_{Q ∈ ∂O} min(γ₂(Q), s₁²)`.
Conclusion: the inequality of Proposition 7.3. -/
theorem prop_7_3_glue2_of_joining2D {ι : Type*} (QO dO : Finset ι)
    {GI p volO volLam s₁ w b C₁ Cw B C_nb ν_empty ν_b ν_D eps : ℝ}
    {V_empty γ : ι → ℝ}
    (hs₁ : 0 < s₁) (hw : 0 < w) (hb : 0 ≤ b) (hC1 : 0 ≤ C₁) (hCw : 0 ≤ Cw)
    (hB : 0 ≤ B) (hCnb : 0 ≤ C_nb)
    (hQO_sub : QO ⊆ dO)
    (hγ_nn : ∀ Q ∈ dO, 0 ≤ γ Q)
    (hνe : ν_empty ≤ 16 * b)
    (hνb : Cw * ν_b ≤ 1 / (2 * w))
    (hνD : Cw * ν_D ≤ 1 / (2 * w))
    (hVempty : ∑ Q ∈ QO, V_empty Q ≤
      B * b * s₁ ^ 2 * (dO.card : ℝ) + C_nb * ∑ Q ∈ dO, min (γ Q) (s₁ ^ 2))
    (hprop61 : -p * volO - eps * volLam -
      (C₁ / w + C₁ * ν_empty + Cw * ν_b + Cw * ν_D) * s₁ * (QO.card : ℝ) -
      (C₁ / s₁) * (∑ Q ∈ QO, V_empty Q) -
      (Cw / s₁) * (∑ Q ∈ QO, min (γ Q) (s₁ ^ 2)) ≤ GI) :
    -p * volO - eps * volLam -
      ((C₁ + 1) * (1 + 16 + B)) * (1 / w + b) * s₁ * (dO.card : ℝ) -
      ((C₁ * C_nb + Cw) / s₁) * (∑ Q ∈ dO, min (γ Q) (s₁ ^ 2)) ≤ GI := by
  have hcard : (QO.card : ℝ) ≤ (dO.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hQO_sub)
  have hcard_nn : 0 ≤ (dO.card : ℝ) := Nat.cast_nonneg _
  have hrate : C₁ / w + C₁ * ν_empty + Cw * ν_b + Cw * ν_D ≤ (C₁ + 1) * (1 / w) + (16 * C₁) * b := by
    have h1 : C₁ * ν_empty ≤ C₁ * (16 * b) := mul_le_mul_of_nonneg_left hνe hC1
    have h2 : (C₁ + 1) * (1 / w) = C₁ / w + 1 / w := by ring
    have h3 : 1 / (2 * w) + 1 / (2 * w) = 1 / w := by field_simp [hw.ne']; ring
    linarith [h1, h2, h3, hνb, hνD]
  have hterm1 : (C₁ / w + C₁ * ν_empty + Cw * ν_b + Cw * ν_D) * s₁ * (QO.card : ℝ) ≤
      ((C₁ + 1) * (1 / w) + 16 * C₁ * b) * s₁ * (dO.card : ℝ) := by
    have h1 : (C₁ / w + C₁ * ν_empty + Cw * ν_b + Cw * ν_D) * s₁ ≤
        ((C₁ + 1) * (1 / w) + 16 * C₁ * b) * s₁ :=
      mul_le_mul_of_nonneg_right hrate hs₁.le
    have hnn : 0 ≤ ((C₁ + 1) * (1 / w) + 16 * C₁ * b) * s₁ := by positivity
    calc (C₁ / w + C₁ * ν_empty + Cw * ν_b + Cw * ν_D) * s₁ * (QO.card : ℝ)
        ≤ ((C₁ + 1) * (1 / w) + 16 * C₁ * b) * s₁ * (QO.card : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ ((C₁ + 1) * (1 / w) + 16 * C₁ * b) * s₁ * (dO.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard hnn
  have hterm2 : (C₁ / s₁) * (∑ Q ∈ QO, V_empty Q) ≤
      (C₁ * B * b) * s₁ * (dO.card : ℝ) +
      ((C₁ * C_nb) / s₁) * (∑ Q ∈ dO, min (γ Q) (s₁ ^ 2)) := by
    have hm := mul_le_mul_of_nonneg_left hVempty (div_nonneg hC1 hs₁.le)
    refine hm.trans (le_of_eq ?_)
    field_simp [hs₁.ne']
  have hterm3 : (Cw / s₁) * (∑ Q ∈ QO, min (γ Q) (s₁ ^ 2)) ≤
      (Cw / s₁) * (∑ Q ∈ dO, min (γ Q) (s₁ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hCw hs₁.le)
    refine Finset.sum_le_sum_of_subset_of_nonneg hQO_sub fun Q hQ _ => ?_
    exact le_min (hγ_nn Q hQ) (sq_nonneg s₁)
  have hlin_b : (C₁ + 1) * (1 / w) + (16 * C₁ + C₁ * B) * b ≤
      ((C₁ + 1) * (1 + 16 + B)) * (1 / w + b) := by
    have hexp : ((C₁ + 1) * (1 + 16 + B)) * (1 / w + b) -
        ((C₁ + 1) * (1 / w) + (16 * C₁ + C₁ * B) * b) =
        (C₁ + 1) * (16 + B) * (1 / w) + (C₁ + 17 + B) * b := by ring
    have hnn : 0 ≤ (C₁ + 1) * (16 + B) * (1 / w) + (C₁ + 17 + B) * b := by positivity
    linarith
  have hlin_scaled : ((C₁ + 1) * (1 / w) + (16 * C₁ + C₁ * B) * b) * s₁ * (dO.card : ℝ) ≤
      ((C₁ + 1) * (1 + 16 + B)) * (1 / w + b) * s₁ * (dO.card : ℝ) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlin_b hs₁.le) hcard_nn
  have hsplit_c : ((C₁ * C_nb + Cw) / s₁) * (∑ Q ∈ dO, min (γ Q) (s₁ ^ 2)) =
      ((C₁ * C_nb) / s₁) * (∑ Q ∈ dO, min (γ Q) (s₁ ^ 2)) +
      (Cw / s₁) * (∑ Q ∈ dO, min (γ Q) (s₁ ^ 2)) := by ring
  linarith [hprop61, hterm1, hterm2, hterm3, hlin_scaled, hsplit_c]

end SquareTJ.Glue2D
