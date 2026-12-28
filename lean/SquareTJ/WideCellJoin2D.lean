-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideCell2D
public import SquareTJ.WideJoinLocalDefs2D
import Mathlib

/-!
# The cell prices in the form used by the local joining statement (`SquareTJ.WideCellJoin2D`)
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Cell

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes
open SquareTJ SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open HubbardCoexistence HubbardFerro HubbardSurface

local instance instDecidableEqSitesWideCellJoin2D {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

/-- **The prices of the active cells hold**, for sides without readings. -/
theorem cellPrices2D : SquareTJ.Wide.Local.CellPrices2D := by
  intro w ς ζ hw hς hs hζ hζw
  obtain ⟨η₀,δ,R₀,hη₀,hδ,hR₀,hρ,h⟩ := wide_cell_prices hw hς hs hζ hζw
  refine ⟨η₀,badRate w ς ζ 24,δ,R₀,hη₀,(badRate_pos (by linarith) (by norm_num) ς ζ).le,hδ,hR₀,hρ,?_⟩
  intro L q l kc _ R θ μ hR hθ hμ h2q hqL hq hl hsmall hd hlo hhi
  obtain ⟨S,hμ0,hside⟩ := h hR hθ hμ zero_lt_one h2q hqL hq hl hsmall hd hlo hhi (A := 24)
  refine ⟨S,hμ0,?_⟩
  intro I κ _ B s K O ht hp hloc
  exact hside B s K O ht hp hloc

end SquareTJ.Wide.Cell
