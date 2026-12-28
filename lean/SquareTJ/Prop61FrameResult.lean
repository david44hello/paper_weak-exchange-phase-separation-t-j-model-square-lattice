-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameMain
public import SquareTJ.Prop61FrameTypes
import Mathlib

/-!
# Proposition 6.1 with a dyadic period (`SquareTJ.Prop61FrameResult`)

The comparison of the cell types is proved in `Prop61FrameTypes`. What remains as input besides
Proposition 5.5 is the joined trial for one draw and the strip statement for the second surface.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open SquareTJ.Statements2D

theorem prop_6_1_dyadic_of_trials {α c₀ : ℝ} (hα : α < 1 / (Real.pi - 1)) (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ 1 / 100) (h55 : Prop_5_5_Bounded α c₀) (hjoin : LocalJoin2D c₀)
    (hS : SecondStrip2D) : Prop_6_1_Dyadic α c₀ :=
  prop_6_1_dyadic_of_prop_5_5_bounded hα hc₀ hc₀' h55 hjoin labelTypes2D hS

end SquareTJ.Prop61Frame
