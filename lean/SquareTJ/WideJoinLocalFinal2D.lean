-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideJoinLocal2D
public import SquareTJ.WideCellJoin2D
import Mathlib

/-!
# The local joining statement without hypotheses (`SquareTJ.WideJoinLocalFinal2D`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Local

/-- **The local joining statement of Section 6**, for every small `c₀`. -/
theorem local_join_2d {c₀ : ℝ} (h0 : 0 < c₀) (h1 : c₀ ≤ 1 / 100) :
    Prop61Frame.LocalJoin2D c₀ :=
  local_join_of_cells h0 h1 Cell.cellPrices2D

end SquareTJ.Wide.Local
