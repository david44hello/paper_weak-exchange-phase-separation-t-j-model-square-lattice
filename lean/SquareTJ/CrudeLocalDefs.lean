-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Crude55Defs
import Mathlib

/-!
# Locality of the near-surface energy: the statement (`SquareTJ.CrudeLocalDefs`)

`crudeQ2D ς ζ R kc P I Y f` depends on the surface `I` only at sites within `5 R` of `Y`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeLocal

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardFerro HubbardSurface

/-- Two regions agree at all sites within `r` of `Y`. -/
def AgreeNear {L : ℕ} [NeZero L] (r : ℝ) (Y I I' : Region .d2 L) : Prop :=
  ∀ y ∈ Y, ∀ z : Sites .d2 L, (torusMaxDist z y : ℝ) ≤ r → (z ∈ I ↔ z ∈ I')

/-- **Locality of `crudeQ2D`.** If two surfaces are adapted to the cells of the same draw and agree
within `5 R` of `Y`, then they have the same near-surface energy in `Y`, for every wave. -/
def CrudeLocal2D : Prop :=
  ∀ (ς ζ R : ℝ), 0 < ς → ς ≤ 1 / 4 → 0 < ζ → ζ ≤ 1 / 100 → 1 ≤ R →
    ∀ (L p l kc : ℕ) [NeZero L] [NeZero p], CellParams L p l → 2 * l ≤ L →
      2 ^ kc ∣ L → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R → (windowSide ζ R : ℝ) ≤ ς * ζ * R →
    ∀ (P : PartDraw .d2 L p l) (I I' : Region .d2 L), CellAdapted P I → CellAdapted P I' →
    ∀ (Y : Region .d2 L), AgreeNear (5 * R) Y I I' → ∀ (f : Wave .d2 L),
      crudeQ2D ς ζ R kc P I Y f = crudeQ2D ς ζ R kc P I' Y f

end SquareTJ.CrudeLocal
