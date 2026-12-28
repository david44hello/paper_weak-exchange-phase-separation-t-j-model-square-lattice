-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Turning
public import HubbardSurface.Sec1Constants
import Mathlib

/-!
# Lemma 4.1. Exact excess on the lattice

μ is the spectral threshold in lattice units, so κ_R = R² μ.
The normalization below uses the full negative spectral integral.
The turning coefficient θ is 1 - α, and the comparison goes in the
required direction whenever θ is at most the reference value.
-/

@[expose] public section
noncomputable section
namespace WeakExchange

open HubbardCoexistence HubbardFerro HubbardFerro.Excess HubbardSurface MeasureTheory
open HubbardTexture (TorMom)

/-- Exact choice of the chemical potential. The integral is in unscaled
lattice momentum, hence the prefactor R². -/
def balanced (d : Dim) (R μ : ℝ) (n s : ℕ) : Prop :=
  R ^ 2 * (∫ p : TorMom d.toNat, negPartE d n s μ p) =
    exchangeDensity d.toNat / R ^ d.toNat

def latticeEnergy (d : Dim) (R μ θ : ℝ) (n s : ℕ)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  R ^ 2 * formQ d θ n s Ω χ Γ - R ^ 2 * μ * Γ.trace.re +
    exchangeDensity d.toNat * Ω.card / R ^ d.toNat

/-- Integral of the local energy discrepancy. The first two terms are
the traces over particles and missing particles, with the appropriate
positive and negative spectral parts. -/
def integratedDefect (d : Dim) (R μ : ℝ) (n s : ℕ)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
  R ^ 2 * (momTrace (posPartE d n s μ) Ω Γ +
    momTrace (negPartE d n s μ) Ω (projMat Ω χ - Γ)) + oscillation d R Ω χ

theorem balance_identity (d : Dim) (R μ θ : ℝ) (n s : ℕ) (hb : balanced d R μ n s)
    (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    latticeEnergy d R μ θ n s Ω χ Γ =
      R ^ 2 * HubbardFerro.excessX d n s μ Ω χ Γ +
      R ^ 2 * (thetaVal d - θ) * turnW d n s Ω χ Γ := by
  unfold latticeEnergy HubbardFerro.excessX formQ
  unfold balanced at hb
  rw [mul_div_right_comm (exchangeDensity d.toNat) (Ω.card : ℝ), ← hb]
  ring

private lemma scaled_boundary (d : Dim) {R μ a c X B : ℝ} (hR : 0 < R) (hμ : 0 < μ)
    (ha : 0 < a) (hc : 0 < c) (hB : 0 ≤ B) (haμ : a ≤ R ^ 2 * μ)
    (hb : c * μ ^ (1 + d.toReal / 2) * B ≤ X) :
    c * a ^ (1 + d.toReal / 2) * (B / R ^ d.toNat) ≤ R ^ 2 * X := by
  have hd := Sec1.dim_toReal_pos d
  have he := Real.rpow_le_rpow ha.le haμ (show 0 ≤ 1 + d.toReal / 2 by positivity)
  rw [scale_power d hR hμ] at he
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le) hB).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ R ^ 2 * R ^ d.toNat by positivity)]

/-- Lemma 4.1 on admissible scales. The constant is independent of the
number of dyadic blocks, the window, the sites, and the state. The
threshold κ_R is in [κ_d/2, 2κ_d], as holds eventually when κ_R → κ_d.
The dimension-three reference coefficient is 0.347. -/
theorem lemma_4_1 (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
      ∀ (μ R θ : ℝ) (s : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ R → θ ≤ thetaVal d → 1 ≤ s →
        η / 2 ≤ Real.sqrt μ * (2 ^ n * s) → Real.sqrt μ * (2 ^ n * s) ≤ η →
        kappaConst d / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ 2 * kappaConst d →
        balanced d R μ n s →
        ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
          (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
          (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
          IsAdmissibleGamma Ω χ Γ →
          c * integratedDefect d R μ n s Ω χ Γ ≤ latticeEnergy d R μ θ n s Ω χ Γ := by
  obtain ⟨b, C, hb, hC, hE⟩ := lemma_2_1_proved d
  have hκ := Sec1.kappaConst_pos d
  have hd := Sec1.dim_toReal_pos d
  let A := (3 : ℝ) ^ d.toNat * 4 * (1 + 2 * kappaConst d * d.toReal)
  let B := b * (kappaConst d / 2) ^ (1 + d.toReal / 2)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(C + A / B)⁻¹, by positivity, fun n hn => ?_⟩
  obtain ⟨η₀, hη₀, he⟩ := hE n hn
  refine ⟨η₀, hη₀, fun η hη hη' => ?_⟩
  obtain ⟨μ₀, hμ₀, he'⟩ := he η hη hη'
  refine ⟨μ₀, hμ₀, ?_⟩
  intro μ R θ s hμ hμ' hr hθ hs hl hu hk₁ hk₂ hbal Ω χ Γ hχ hΓ
  have hR : 0 < R := by linarith
  have hW := (excessX_eq_pos_neg_sub_turnW d n s hn hs μ Ω χ hχ Γ hΓ).2
  have hbm := boundary_nonneg d hμ Ω χ
  have H := he' μ s hμ hμ' hs hl hu Ω χ Γ hχ hΓ
  let X := HubbardFerro.excessX d n s μ Ω χ Γ
  have hfirst : b * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ ≤ X :=
    (le_add_of_nonneg_right (mul_nonneg hb.le hW)).trans H.1
  have hscale : B * (boundaryB d μ Ω χ / R ^ d.toNat) ≤ R ^ 2 * X :=
    scaled_boundary d hR hμ (half_pos hκ) hb hbm hk₁ hfirst
  have hosc : oscillation d R Ω χ ≤ A / B * (R ^ 2 * X) := by
    have ho := oscillation_bound d hr hμ hk₂ Ω χ
    rw [mul_div_assoc] at ho
    refine ho.trans ?_
    calc
      _ = A / B * (B * (boundaryB d μ Ω χ / R ^ d.toNat)) := by
        change A * _ = _
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  rw [balance_identity d R μ θ n s hbal]
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hθ)) hW))
  rw [inv_mul_le_iff₀ (by positivity)]
  unfold integratedDefect
  change _ ≤ (C + A / B) * (R ^ 2 * X)
  have htrace : momTrace (posPartE d n s μ) Ω Γ +
      momTrace (negPartE d n s μ) Ω (projMat Ω χ - Γ) ≤ C * X := H.2.1
  linarith only [mul_le_mul_of_nonneg_left htrace (sq_nonneg R), hosc]

end WeakExchange
