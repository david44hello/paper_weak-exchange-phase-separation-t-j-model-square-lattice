-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Prop61FrameResult
public import SquareTJ.Prop61FrameSecond
public import SquareTJ.CrudeLocalMain
import Mathlib

/-!
# Proposition 6.1 from Proposition 5.5 and the local joins (`SquareTJ.Prop61FrameClosed`)

The strip statement for the second surface is proved here, so the only inputs of the averaging
frame are `Prop_5_5_Bounded` and the per-draw trial states `LocalJoin2D`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Prop61Frame

open SquareTJ.Statements2D

/-- The strip price of the second surface. -/
theorem secondStrip2D : SecondStrip2D := secondStrip2D_of_local CrudeLocal.crudeLocal2D

/-- **Proposition 6.1 for the correct periods**, from Proposition 5.5 and the local joins. -/
theorem prop_6_1_dyadic_of_join {α c₀ : ℝ} (hα : α < 1 / (Real.pi - 1)) (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ 1 / 100) (h55 : Prop_5_5_Bounded α c₀) (hjoin : LocalJoin2D c₀) :
    Prop_6_1_Dyadic α c₀ :=
  prop_6_1_dyadic_of_trials hα hc₀ hc₀' h55 hjoin secondStrip2D

end SquareTJ.Prop61Frame
