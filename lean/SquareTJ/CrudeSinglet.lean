-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeSingletPathsHole
public import SquareTJ.CrudeSingletSumsDense
public import SquareTJ.CrudeSingletSumsBound
public import SquareTJ.CrudeSingletSumsVar
public import SquareTJ.CrudeSingletSparse
public import SquareTJ.CrudeSingletTransfer
public import SquareTJ.CrudeSingletCrowdedMain
public import SquareTJ.CrudeSingletFinal
import Mathlib

/-!
# Proposition 4.1 (`h:prop:singlets`) for the cells of the random partition

`singletBound : Crude55.SingletBound`, without hypotheses. The parts are listed in
CrudeSingletDefs.lean.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeSinglet

/-- Proposition 4.1 for one cell. -/
theorem cellBound : CellBound :=
  cellBound_of (cellDense_of movePaths)
    (cellSparse_of movePaths holePaths (cellDense_of movePaths) (cellVar_of holePaths))

/-- **Proposition 4.1 (`h:prop:singlets`)** on the torus, in the form of Crude55Defs.lean. -/
theorem singletBound : Crude55.SingletBound :=
  singletBound_of cellBound transfer crowded

end SquareTJ.CrudeSinglet
