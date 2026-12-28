-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorInputs
import Mathlib

/-! # Restriction to the grids occurring in the contour argument -/

@[expose] public section
noncomputable section
namespace WeakExchange.Exterior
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
      ∀ μ : ℝ, 0 < μ → balanced .d3 R μ W.n W.s → ∀ ξ : ℝ, 0 < ξ →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
      ∀ (K : Cells .d3 L R w), K.k ∣ q → K.offset = 0 →
      ∀ p : ℕ, CellParams L p (side R) → 8 * side R ≤ q → ∀ O : Region .d3 L,
      IsGridUnion (cornerTorusGrid .d3 L q) O →
      let π := law hq p (side R) O
      SurfaceLaw .d3 R w 10 q O π →
      ∀ t : Pair .d3 L, Pair.Replacement W K μ η a C₂ c ε ξ q O π.complRegion t

theorem grid_of_replacement {α : ℝ} (h : ReplacementEstimate α) :
    GridReplacement α := by
  obtain ⟨H,hH,h⟩ := h
  refine ⟨H,hH,?_⟩
  intro C₂ hC
  obtain ⟨a,ha,h⟩ := h C₂ hC
  refine ⟨a,ha,?_⟩
  intro w hw
  obtain ⟨ρ,η₀,hρ,hρ',hη,h⟩ := h w hw
  refine ⟨ρ,η₀,hρ,hρ',hη,?_⟩
  intro η he he'
  obtain ⟨c,hc,h⟩ := h η he he'
  refine ⟨c,hc,?_⟩
  intro S hS ε hε
  obtain ⟨R₀,hR,h⟩ := h S hS ε hε
  refine ⟨R₀,hR,?_⟩
  intro R hr q hq hp hsize W hα hδ hs hstop μ hμ hb ξ hξ
  filter_upwards [h R hr q hq hp hsize W hα hδ hs hstop μ hμ hb ξ hξ] with L hL
  intro _ hEven hd K hk hk0 p hm _ O _
  exact hL hEven hd K hk hk0 p hm O

end WeakExchange.Exterior
