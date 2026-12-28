-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorInputs
import Mathlib

/-! # Restriction to the grids occurring in the contour argument -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.Exterior
open WeakExchange WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardFerro HubbardSurface Filter Topology

/-- The deterministic set whose planes are snapped is itself a grid union.
The small boxes of the measurement are at most one eighth of a grid side. -/
def GridReplacement (α : ℝ) : Prop :=
  ∃ H : ℝ, 1 ≤ H ∧ ∀ C₂ : ℝ, H ≤ C₂ → ∃ a : ℝ, 1 ≤ a ∧
    ∀ w : ℝ, a ≤ w →
    ∃ ρ η₀ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ c : ℝ, 1000*w ≤ c ∧
    ∀ S : ℝ, c ≤ S → ∀ ε : ℝ, 0 < ε →
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc c S →
      ∀ W : Window, W.α = α → W.δ = 1/16 → R₀ ≤ W.s → (W.stop:ℝ)/R ≤ 1/R₀ →
      ∀ μ : ℝ, 0 < μ → balanced .d2 R μ W.n W.s → ∀ ξ : ℝ, 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
      ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ p : ℕ, CellParams L p (side R) → 8 * side R ≤ q → ∀ O : Region .d2 L,
      IsGridUnion (cornerTorusGrid .d2 L q) O →
      let π := law hq p (side R) O
      SurfaceLaw .d2 R w 10 q O π →
      ∀ t : Pair .d2 L, Pair.Replacement W K μ η a C₂ c ε ξ q O π.complRegion t

end SquareTJ.Collar2D.Exterior
