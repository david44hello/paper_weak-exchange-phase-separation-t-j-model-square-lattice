-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
import Mathlib

/-!
# Theorem 3.1 with a free coefficient of the remainder (`SquareTJ.Theorem31Coeff`)

`Theorem_3_1_Physical α` has the coefficient `1 / (π - 1) - α` in front of the mean of `X`.
`Theorem_3_1_Coeff α a` has `a` there. Everything that uses Theorem 3.1 needs only `0 < a`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Statements2D

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.CellSurface
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Filter Topology
open scoped BigOperators

/-- **Theorem 3.1 with the coefficient `a`.** Word for word `Theorem_3_1_Physical α`, with `a` in
place of `1 / (π - 1) - α`. -/
def Theorem_3_1_Coeff (α a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (c₁ : ℝ), 0 < c₁ →
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ (p : ℕ) [NeZero p], CellParams L p l →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (f : Wave .d2 L),
            let s₁ := (q : ℝ) / R;
            let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
            let n_chi := occupation .d2 (thicken .d2 R suppChi) f;
            a * R ^ 2 * partRemainderXMean2D p l b_iso χ f -
              C * δ * (Absorb.weightedKinetic .d2 R χ f + Absorb.weightedOccupation χ f +
                s₁⁻¹ ^ 2 * n_chi) ≤
              D_chi p l W R χ hχ f

/-- Theorem 3.1 is the case `a = 1 / (π - 1) - α`. -/
theorem theorem_3_1_coeff_of_physical {α : ℝ} (h : Theorem_3_1_Physical α) :
    Theorem_3_1_Coeff α (1 / (Real.pi - 1) - α) := h

end SquareTJ.Statements2D
