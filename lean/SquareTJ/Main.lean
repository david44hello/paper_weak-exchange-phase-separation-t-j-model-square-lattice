-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Model
public import WeakExchange.JointLeaf
public import WeakExchange.AffineLeaf
public import WeakExchange.Corollary
import Mathlib

/-!
# Theorems 1.1, 1.3 and Corollary 1.2 from Proposition 2.1 (`prop:leaf2`)

Proved here: the step from Proposition 2.1 (`LeafLaw .d2`) to Theorem 1.1 (`thm:main`),
Theorem 1.3 (`thm:space`) and Corollary 1.2 (`cor:limit`). What the paper takes from
Sections 2 and 3 of `[J]` for this step is proved in `WeakExchange` for a general dimension.

Hypothesis: Proposition 2.1, as the argument `hl` of each theorem. The last theorem starts
from `JointLaw .d2` instead.

Missing: Proposition 2.1 itself. `SquareTJ.Assembly2D` derives it from Theorem 3.1,
Proposition 6.1 and `[J]`, Prop. 15.1, and these three are hypotheses there.
-/

@[expose] public section
noncomputable section
namespace SquareTJ

open WeakExchange

/-- **Theorems 1.1 and 1.3 (`thm:main`, `thm:space`)** from Proposition 2.1 (`prop:leaf2`). -/
theorem theorems_1_1_and_1_3_of_prop_2_1 (hl : Proposition_2_1) : Theorems_1_1_and_1_3 :=
  WeakExchange.joint_of_leaf .d2 hl

/-- **Theorem 1.1 (`thm:main`)** from Proposition 2.1 (`prop:leaf2`). -/
theorem theorem_1_1_of_prop_2_1 (hl : Proposition_2_1) : Theorem_1_1 :=
  WeakExchange.affine_of_leaf .d2 hl

/-- **Corollary 1.2 (`cor:limit`)** from Proposition 2.1 (`prop:leaf2`). -/
theorem corollary_1_2_of_prop_2_1 (hl : Proposition_2_1) : Corollary_1_2 :=
  WeakExchange.limiting_of_leaf .d2 hl

/-- **Corollary 1.2 (`cor:limit`)** from Theorems 1.1 and 1.3 (`JointLaw .d2`). -/
theorem corollary_1_2_of_joint (hj : Theorems_1_1_and_1_3) : Corollary_1_2 :=
  WeakExchange.limitingLaw_of_joint hj

end SquareTJ
