-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarAssembly2D
public import SquareTJ.Prop61FrameClosed
public import SquareTJ.WideJoinLocalFinal2D
public import SquareTJ.Crude55Final
public import SquareTJ.CrudeSinglet
public import SquareTJ.LargeSquares2D
import all SquareTJ.ReductionLaw2D
import Mathlib

/-!
# The headline results with the dyadic joining estimate and the proved collar (`SquareTJ.Headline2D`)

Proposition 2.1, Theorems 1.1 and 1.3 and Corollary 1.2 from two hypotheses:
`Theorem_3_1_Physical α` and the joining estimate `Prop61Frame.Prop_6_1_Dyadic α c₀`, which is
Proposition 6.1 for base lengths with the dyadic period of the paper. The one-body collar of
Proposition 7.4 is proved in `SquareTJ.CollarGridPrice2D` and is no hypothesis here.

`two_dimensional_of_theorem_3_1_and_prop_5_5_bounded` replaces the joining estimate by Proposition 5.5
for bounded base lengths. Section 6 is proved, with the dyadic period.
`large_squares_of_headline` gives Theorem 1.3 on squares larger than any given bound, as in the abstract.
`two_dimensional_of_theorem_3_1_and_lemma_5_3` has Lemma 5.3 (`GradBound`) in place of Proposition 5.5.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Headline2D

open WeakExchange WeakExchange.Absorb WeakExchange.Exterior
open SquareTJ SquareTJ.Leaf2D SquareTJ.OneBody2D SquareTJ.Glue2D SquareTJ.Exterior2D
open SquareTJ.Statements2D SquareTJ.Assembly2D SquareTJ.Collar2D SquareTJ.Prop61Frame
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/-- The four headline results from Theorem 3.1 and the dyadic form of Proposition 6.1. -/
theorem two_dimensional_of_theorem_3_1_and_dyadic_joining {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α) (h61 : Prop_6_1_Dyadic α c₀) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 := by
  obtain ⟨H_T, cT, b₀, cp, hHT, hcT, hb₀, hb₈, hcp, s, hs, hbud⟩ := torus_cube_budgets .d2
  obtain ⟨P⟩ := package_of_balanced_grid_2D hc₀ hc₀1 hα hα_lt
    (ReductionLaw2D.reduction2DEstimate2D_of_theorem_3_1 hc₀ hc₀1 hα hα_lt h31)
    hHT hcT hb₀ hb₈ hcp hs hbud
    (GlueLaw2D.gluing_at_balanced_scale_2d_of_dyadic hc₀ hc₀1 hα hα_lt h31 h61 hHT hcT hb₀ hb₈
      hs hbud)
    (Collar2D.TruncatedPair.grid_replacement α)
  exact main_theorems_of_section7 P

/-- The four headline results from Theorem 3.1 and Proposition 5.5 for bounded base lengths.
All of Section 6 is proved: the joined trial state, its averages and the second surface. -/
theorem two_dimensional_of_theorem_3_1_and_prop_5_5_bounded {α c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1 / 100) (hα : alphaMin2D ≤ α) (hα_lt : α < alphaMax2D)
    (h31 : Theorem_3_1_Physical α) (h55 : Prop_5_5_Bounded α c₀) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 :=
  two_dimensional_of_theorem_3_1_and_dyadic_joining hc₀ hc₀1 hα hα_lt h31
    (prop_6_1_dyadic_of_join (hα_lt.trans ReductionLaw2D.alphaMax2D_lt_alpha2) hc₀ hc₀1 h55
      (Wide.Local.local_join_2d hc₀ hc₀1))

/-- The four headline results from Theorem 3.1 and Lemma 5.3 (`GradBound`). Proposition 4.1,
Lemmas 5.1 and 5.4 and all of Section 6 are proved. -/
theorem two_dimensional_of_theorem_3_1_and_lemma_5_3 {α : ℝ} (hα : alphaMin2D ≤ α)
    (hα_lt : α < alphaMax2D) (h31 : Theorem_3_1_Physical α) (hG : Crude55.GradBound) :
    Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2 :=
  two_dimensional_of_theorem_3_1_and_prop_5_5_bounded (c₀ := 1 / 100) (by norm_num) le_rfl hα hα_lt
    h31 (prop_5_5_bounded_of_physical
      (Crude55.prop_5_5_physical_of_grad_singlets_and_theorem_3_1 hG CrudeSinglet.singletBound h31))

/-- **Theorems 1.1 and 1.3 on large squares**: the side of the squares may exceed any given bound.
This is the form of the abstract. `Theorems_1_1_and_1_3` allows squares of one site. -/
theorem large_squares_of_headline
    (h : Proposition_2_1 ∧ Theorems_1_1_and_1_3 ∧ Theorem_1_1 ∧ Corollary_1_2) :
    LargeSquares.LargeJointLaw .d2 :=
  LargeSquares.large_joint_of_leaf .d2 h.1

end SquareTJ.Headline2D
