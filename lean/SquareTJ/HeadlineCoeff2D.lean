-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Headline2D
import all SquareTJ.ReductionLaw2D
import Mathlib

/-!
# The headline results from a weaker form of Theorem 3.1 (`SquareTJ.HeadlineCoeff2D`)

`Theorem_3_1_Coeff α a` is Theorem 3.1 with the coefficient `a` in front of the mean of `X`, in place
of `1 / (π - 1) - α`. The four headline results need only `0 < a`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Headline2D

open WeakExchange WeakExchange.Absorb WeakExchange.Exterior
open SquareTJ SquareTJ.Leaf2D SquareTJ.OneBody2D SquareTJ.Glue2D SquareTJ.Exterior2D
open SquareTJ.Statements2D SquareTJ.Assembly2D SquareTJ.Collar2D SquareTJ.Prop61Frame
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-- The four headline results from Theorem 3.1 with a coefficient `a > 0` and the dyadic form of
Proposition 6.1. -/
theorem two_dimensional_of_theorem_3_1_and_dyadic_joining_coeff {α a c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (ha : 0 < a) (h31 : Theorem_3_1_Coeff α a) (h61 : Prop_6_1_Dyadic α c₀) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 := by
  obtain ⟨H_T, cT, b₀, cp, hHT, hcT, hb₀, hb₈, hcp, s, hs, hbud⟩ := torus_cube_budgets .d2
  obtain ⟨P⟩ := package_of_balanced_grid_2D hc₀ hc₀1 hα hα_lt
    (ReductionLaw2D.reduction2DEstimate2D_of_theorem_3_1_coeff hc₀ hc₀1 hα hα_lt ha h31)
    hHT hcT hb₀ hb₈ hcp hs hbud
    (GlueLaw2D.gluing_at_balanced_scale_2d_of_dyadic_coeff hc₀ hc₀1 hα hα_lt ha h31 h61 hHT hcT
      hb₀ hb₈ hs hbud)
    (Collar2D.TruncatedPair.grid_replacement α)
  exact main_theorems_of_section7 P

/-- The four headline results from Theorem 3.1 with a coefficient `a > 0` and Proposition 5.5 for
bounded base lengths. -/
theorem two_dimensional_of_theorem_3_1_and_prop_5_5_bounded_coeff {α a c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (ha : 0 < a) (h31 : Theorem_3_1_Coeff α a) (h55 : Prop_5_5_Bounded α c₀) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 :=
  two_dimensional_of_theorem_3_1_and_dyadic_joining_coeff hc₀ hc₀1 hα hα_lt ha h31
    (prop_6_1_dyadic_of_join (hα_lt.trans ReductionLaw2D.alphaMax2D_lt_alpha2) hc₀ hc₀1 h55
      (Wide.Local.local_join_2d hc₀ hc₀1))

/-- **The four headline results from Theorem 3.1 with any coefficient `a > 0` and Lemma 5.3**
(`GradBound`). -/
theorem two_dimensional_of_theorem_3_1_and_lemma_5_3_coeff {α a : ℝ} (hα : alphaMin2D ≤ α)
    (hα_lt : α < alphaMax2D) (ha : 0 < a) (h31 : Theorem_3_1_Coeff α a)
    (hG : Crude55.GradBound) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 :=
  two_dimensional_of_theorem_3_1_and_prop_5_5_bounded_coeff (c₀ := 1 / 100) (by norm_num) le_rfl hα
    hα_lt ha h31 (prop_5_5_bounded_of_physical
      (Crude55.prop_5_5_physical_of_grad_singlets_and_theorem_3_1_coeff hG
        CrudeSinglet.singletBound ha h31))

end SquareTJ.Headline2D
