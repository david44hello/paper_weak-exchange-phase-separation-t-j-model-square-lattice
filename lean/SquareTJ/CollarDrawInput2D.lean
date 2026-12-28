-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.DrawMean
public import SquareTJ.CollarGridReplacement2D
import Mathlib

/-! # From the individual exterior draws to the one-body replacement -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D.TruncatedPair
open WeakExchange WeakExchange.TruncatedPair
open CellSurface HotCubes HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open Filter Topology

/-- This estimate concerns only the exterior part of the individual
one-body construction. The coefficient c is fixed before w. The width ζ
can be chosen as small as necessary for the near-energy estimate. -/
def DrawEstimate (α : ℝ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ w : ℝ, c ≤ w →
    ∃ ς ζ₀ : ℝ, 0 < ς ∧ ς ≤ 1/32 ∧ 0 < ζ₀ ∧
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ → ζ ≤ 1/200 →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ b s₀ : ℝ, 0 ≤ b ∧ 1000*w ≤ s₀ ∧
    ∀ S : ℝ, s₀ ≤ S → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R (ς*ζ) q → (q:ℝ)/R ∈ Set.Icc s₀ S →
      ∀ W : Window, W.α = α → W.δ = 1/16 → R₀ ≤ W.s → (W.stop:ℝ)/R ≤ 1/R₀ →
      ∀ μ : ℝ, 0 < μ → balanced .d2 R μ W.n W.s →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L → 2*q < L →
      ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ m : ℕ, CellParams L m (Exterior.side R) → 8 * Exterior.side R ≤ q →
      ∀ O : Region .d2 L, IsGridUnion (cornerTorusGrid .d2 L q) O →
      let π := Exterior.law hq m (Exterior.side R) O
      SurfaceLaw .d2 R w 10 q O π →
      ∀ kc : ℕ, 2^(kc+1) ∣ L → ((2^kc:ℕ):ℝ) ≤ ς*ζ*R → ς*ζ*R < ((2^(kc+1):ℕ):ℝ) →
      ∀ p : Pair .d2 L, ∃ v : Region .d2 L → Sites .d2 L → Fin 3 → ℝ,
        ∀ (i : SpinGrid.Index w) (I : Region .d2 L), 0 < π.complRegion.weight I →
          ExteriorDraw W K μ η ς ζ kc q O p c b v i I

/-- The near-surface coefficient can be made small even if a further
smallness threshold on ζ is imposed before the estimate. -/
lemma thin_layer {w C₂ u : ℝ} (hw : 0 < w) (hC : 0 ≤ C₂) (hu : 0 < u) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ u ∧ ζ ≤ 1/200 ∧
      2 * NearSurface.areaFactor .d2 * ζ * NearSurface.capFactor .d2 C₂ ≤ 1/w := by
  obtain ⟨t,ht,ht',h⟩ := NearSurface.choose_layer .d2 hw hC
  have ha := NearSurface.areaFactor_pos .d2
  have hb : 0 ≤ NearSurface.capFactor .d2 C₂ := by unfold NearSurface.capFactor; positivity
  exact ⟨min u t, lt_min hu ht, min_le_left _ _, (min_le_right _ _).trans ht',
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hb) h⟩

end SquareTJ.Collar2D.TruncatedPair
