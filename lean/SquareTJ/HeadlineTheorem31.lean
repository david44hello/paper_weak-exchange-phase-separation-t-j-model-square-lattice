-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.HeadlineCoeff2D
public import SquareTJ.MeshMain
import Mathlib

/-!
# The headline results from Theorem 3.1 alone (`SquareTJ.HeadlineTheorem31`)

Lemma 5.3 is proved (`CrudeGrad.gradient`). So Proposition 2.1, Theorems 1.1 and 1.3 and
Corollary 1.2 need one hypothesis: Theorem 3.1 with any positive coefficient of the remainder `X`,
for one `α` with `0.466 ≤ α < 7/15`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Headline2D

open SquareTJ.Statements2D

/-- **The four headline results from Theorem 3.1 with any coefficient `a > 0`.** -/
theorem two_dimensional_of_theorem_3_1_coeff {α a : ℝ} (hα : alphaMin2D ≤ α)
    (hα_lt : α < alphaMax2D) (ha : 0 < a) (h31 : Theorem_3_1_Coeff α a) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 :=
  two_dimensional_of_theorem_3_1_and_lemma_5_3_coeff hα hα_lt ha h31 CrudeGrad.gradient

/-- The four headline results from Theorem 3.1 as printed. -/
theorem two_dimensional_of_theorem_3_1 {α : ℝ} (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 :=
  two_dimensional_of_theorem_3_1_and_lemma_5_3 hα hα_lt h31 CrudeGrad.gradient

end SquareTJ.Headline2D
