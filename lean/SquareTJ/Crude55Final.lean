-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Main
public import SquareTJ.Crude55HopFinal
public import SquareTJ.CrudeAngleFinal
import Mathlib

/-!
# Proposition 5.5 from Lemma 5.3, Proposition 4.1 and Theorem 3.1 (`SquareTJ.Crude55Final`)

Lemma 5.1 (`CrudeAngle.angleBound`) and Lemma 5.4 (`Crude55.hopBound`) are proved. What remains as
a hypothesis is Lemma 5.3 (`GradBound`), Proposition 4.1 (`SingletBound`) and Theorem 3.1.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Crude55

open SquareTJ.Statements2D

/-- **Proposition 5.5 (`h:prop:crude2`)** from Lemma 5.3, Proposition 4.1 and Theorem 3.1. -/
theorem prop_5_5_physical_of_grad_singlets_and_theorem_3_1 {α c₀ : ℝ} (hG : GradBound)
    (hS : SingletBound) (h31 : Theorem_3_1_Physical α) : Prop_5_5_Physical α c₀ :=
  prop_5_5_physical_of_lemmas_and_theorem_3_1 CrudeAngle.angleBound hG hopBound hS h31

/-- **Proposition 5.5** from Lemma 5.3, Proposition 4.1 and Theorem 3.1 with any coefficient
`a₃₁ > 0`. -/
theorem prop_5_5_physical_of_grad_singlets_and_theorem_3_1_coeff {α a₃₁ c₀ : ℝ} (hG : GradBound)
    (hS : SingletBound) (ha₃₁ : 0 < a₃₁) (h31 : Theorem_3_1_Coeff α a₃₁) :
    Prop_5_5_Physical α c₀ :=
  prop_5_5_physical_of_lemmas_and_theorem_3_1_coeff CrudeAngle.angleBound hG hopBound hS ha₃₁ h31

end SquareTJ.Crude55
