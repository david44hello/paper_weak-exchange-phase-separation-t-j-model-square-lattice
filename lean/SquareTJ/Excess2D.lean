-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Model
public import WeakExchange.Excess
import Mathlib

/-!
# Lemma 7.1 (`lem:excess2`) for the form without the threshold

For `0.466 < α < α₂` (where `HubbardPlane.alpha2 = 0.875 / 1.875 = 7/15 ≈ 0.46667` is the
rational lower bound from `[III]` strictly below the paper's `1 / (π - 1) ≈ 0.46694`), the
turning parameter `θ = 1 - α` satisfies `θ ≤ 0.534 = thetaVal .d2`. Directly instantiating
`WeakExchange` (`[J]`, Lem. 4.1 for `d = .d2`) gives the exact
2D lattice excess lower bound `c * integratedDefect .d2 R μ n s Ω χ Γ ≤ latticeEnergy .d2 R μ (1 - α) n s Ω χ Γ`
with an absolute constant `c > 0` independent of `n`, `ε`, `R`, `Ω`, `χ`, `Γ`.

Proved here: this bound, for scales, `μ` and `R` in the ranges listed in the theorem.

Missing from the printed lemma: `latticeEnergy` is built with the form `formQ`, which is
`Tr(w Γ) - (1 - α) 𝒲(Γ)` without the threshold `δ₁`. The paper uses the form `bar{\mathcal Q}` with
the threshold. The inequality between the two is `WeakExchange.formQ_le_latQbar_d2`, for
`α = 0.466`. The two facts are not joined here to the statement of the paper.
-/

@[expose] public section
noncomputable section
namespace SquareTJ

open HubbardCoexistence HubbardFerro WeakExchange

/-- **Lemma 7.1 (`lem:excess2`) for the form `formQ` without the threshold**, on `ℤ²` and for any turning
parameter `α ≥ 0.466` (in particular `0.466 < α < α₂`). The constant `c > 0` is universal. -/
theorem lemma_7_1_excess2 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
      ∀ (μ R α : ℝ) (s : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ R → alphaMin2D ≤ α → 1 ≤ s →
        η / 2 ≤ Real.sqrt μ * (2 ^ n * s) → Real.sqrt μ * (2 ^ n * s) ≤ η →
        kappaConst .d2 / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ 2 * kappaConst .d2 →
        balanced .d2 R μ n s →
        ∀ (Ω : Finset (Lattice .d2)) (χ : Lattice .d2 → Fin 2 → ℂ)
          (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
          (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
          IsAdmissibleGamma Ω χ Γ →
          c * integratedDefect .d2 R μ n s Ω χ Γ ≤
            latticeEnergy .d2 R μ (1 - α) n s Ω χ Γ := by
  obtain ⟨c, hc, h41⟩ := WeakExchange.lemma_4_1 .d2
  refine ⟨c, hc, fun n hn => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := h41 n hn
  refine ⟨η₀, hη₀, fun η hη1 hη2 => ?_⟩
  obtain ⟨μ₀, hμ₀, hμ⟩ := hη η hη1 hη2
  refine ⟨μ₀, hμ₀, fun μ R α s hμ1 hμ2 hR hα hs hlo hhi hk1 hk2 hbal Ω χ Γ hχ hΓ => ?_⟩
  have hθ : 1 - α ≤ thetaVal .d2 := by
    have : (0.466 : ℝ) ≤ α := hα
    norm_num [thetaVal]
    linarith
  exact hμ μ R (1 - α) s hμ1 hμ2 hR hθ hs hlo hhi hk1 hk2 hbal Ω χ Γ hχ hΓ

end SquareTJ
