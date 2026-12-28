-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.HeadlineTheorem31
public import SquareTJ.LargeSquares2D
public import SquareTJ.GainFromPoint
public import SquareTJ.GainRowJoin
public import SquareTJ.GainZero
public import SquareTJ.GainFive
import Mathlib

/-!
# Unconditional headline theorems for the square-lattice t-J model (`SquareTJ.HeadlineFinal2D`)

Combines:
- `GainZero.row_zero_verified : RowZeroEstimate` (T3)
- `GainFive.row_rem_verified : RowRemEstimate` (T5)
- `GainRowJoin.directional_of_two` → `GainFromPoint.endpoints_of_directional`
  → `GainEndpoints.internal_of_endpoints` → `GainComparison.gain_of_internal`
  giving `Theorem_3_1_Coeff alphaMin2D (1 / 2000)` (Theorem 3.1 at `α = 0.466` with positive
  remainder coefficient `1 / 2000`, which suffices for all downstream main claims),
- `Headline2D.two_dimensional_of_theorem_3_1_coeff` giving `Proposition_2_1`,
  `Theorems_1_1_and_1_3`, `Theorem_1_1`, and `Corollary_1_2`, and
- `LargeSquares.large_joint_of_leaf .d2` / `LargeSquares.large_squares_of_leaf` giving the
  strengthened version 2 (Zenodo `25703934`) Theorem 1.3 on arbitrarily large
  squares with shared `Jν` threshold and common translation.

Zero unproved hypotheses; only Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Headline2D

open SquareTJ.Statements2D SquareTJ.Large31 SquareTJ.LargeSquares
open WeakExchange WeakExchange.CellSurface WeakExchange.Outside WeakExchange.JointState
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-- **Theorem 3.1 (positive-coefficient form at `α = 0.466`, `a = 1 / 2000`).** -/
theorem theorem_3_1_coeff_259K : Theorem_3_1_Coeff alphaMin2D (1 / 2000) :=
  gain_of_internal (internal_of_endpoints (endpoints_of_directional
    (directional_of_two row_zero_verified row_rem_verified)))

/-- **Main results of the square-lattice t-J paper (unconditional):**
`Proposition_2_1` (leaf energy lower bound), `Theorems_1_1_and_1_3`, `Theorem_1_1` (affinity of the
energy), and `Corollary_1_2` (attainment of the maximal linear endpoint and limiting behavior). -/
theorem main_theorems_259K :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 :=
  two_dimensional_of_theorem_3_1_coeff le_rfl (by unfold alphaMin2D alphaMax2D HubbardPlane.alpha2; norm_num)
    (by norm_num) theorem_3_1_coeff_259K

theorem proposition_2_1_259K : Proposition_2_1 := main_theorems_259K.1

theorem theorem_1_1_259K : Theorem_1_1 := main_theorems_259K.2.2.1

theorem corollary_1_2_259K : Corollary_1_2 := main_theorems_259K.2.2.2

/-- **Theorems 1.1 and 1.3 for version 2 (arbitrarily large squares, unconditional).** -/
theorem theorems_1_1_and_1_3_v2_259K : LargeJointLaw .d2 :=
  large_joint_of_leaf .d2 proposition_2_1_259K

/-- Explicit expanded statement of version 2 Theorems 1.1 and 1.3 on arbitrarily large squares. -/
theorem large_squares_v2_259K :
    ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ Jν : ℝ, 0 < Jν ∧ ∀ J : ℝ, 0 < J → J ≤ Jν →
      HasEnergyLimit .d2 J ∧ AffineAt .d2 J ν ∧
      ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ (ℓ : ℝ) (q L₀ : ℕ),
        B < ℓ ∧ 0 < ℓ ∧ 0 < q ∧ ℓ * polaronR .d2 (4 / J) = q ∧ q ≤ L₀ ∧
        ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → L₀ ≤ L →
        ∀ h : ℕ, h ≤ torusSites .d2 L →
          (h : ℝ) ≤ cutoff .d2 J ν * (torusSites .d2 L : ℝ) →
        ∀ ρ : State .d2 L, IsTJGround .d2 L (4 / J) h ρ →
        ∀ O : Finset (Site Dim.d2.toNat L), O.Nonempty →
          ∃ z : Site Dim.d2.toNat L, middleFraction .d2 ρ ν ε ℓ q O z ≤ ε :=
  large_squares_of_leaf proposition_2_1_259K

end SquareTJ.Headline2D
