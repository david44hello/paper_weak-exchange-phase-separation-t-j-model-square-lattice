-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.WideHotEnergy2D
public import WeakExchange.ForcedFullAll
public import WeakExchange.FullChargeSide
import Mathlib

/-!
# The cell prices used by the local joining statement (`SquareTJ.WideJoinLocalDefs2D`)

`CellPrices2D` is the exact form in which the prices of the active cells enter. The sides have no
readings, so the family `B.family` of the free cells is given separately from the side.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Wide.Local

open MeasureTheory WeakExchange WeakExchange.JointState WeakExchange.HotCubes
open SquareTJ SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.Wide.Hot
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

local instance instDecidableEqSitesWideJoinLocalDefs2D {d : Dim} {L : ℕ} :
    DecidableEq (Sites d L) := inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))

/-- Cold price of one surface cube: area over `w`, empty cells and bad cells. -/
def coldPrice {L : ℕ} [NeZero L] {R w : ℝ} {I : Region .d2 L} {ι κ : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (s : Side I 1 ∅ ι κ) (K : Cells .d2 L R w) (q : ℕ) (θ b : ℝ)
    (z : Sites .d2 L) : ℝ :=
  FullCharge.totalAreaFactor .d2 24 / w * ((q : ℝ) / R) ^ (Dim.d2.toNat - 1) +
    FullKeepMany.shellFactor .d2 24 * cubeV (readMeasure I 1 ∅ ι) s.mass K θ q I s.pair z +
    b * cubeB (readMeasure I 1 ∅ ι) s.mass K θ q I s.pair z

/-- Hot price of one surface cube: area and empty cells. -/
def hotAreaPrice {L : ℕ} [NeZero L] {R w : ℝ} {I : Region .d2 L} {ι κ : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (s : Side I 1 ∅ ι κ) (K : Cells .d2 L R w) (q : ℕ) (θ : ℝ)
    (z : Sites .d2 L) : ℝ :=
  ForcedFull.totalHotFactor .d2 24 * ((q : ℝ) / R) ^ (Dim.d2.toNat - 1) +
    FullKeepMany.shellFactor .d2 24 * cubeV (readMeasure I 1 ∅ ι) s.mass K θ q I s.pair z

/-- **Prices of the active cells** for sides without readings, averaged over the grid of
directions. The threshold `θ₀`, the rate `b` of the bad cells and the window for the slope are
chosen after `w`, `ς` and `ζ`. -/
def CellPrices2D : Prop :=
  ∀ {w ς ζ : ℝ}, 24 ≤ w → 0 < ς → ς < 1 → 0 < ζ → ζ * w ≤ 1 / 100 →
    ∃ θ₀ b δ R₀ : ℝ, 0 < θ₀ ∧ 0 ≤ b ∧ 0 < δ ∧ 2 ≤ R₀ ∧ 2 * θ₀ < rhoStarConst .d2 ∧
      ∀ {L q l kc : ℕ} [NeZero L] {R θ μ : ℝ},
        R₀ ≤ R → θ ≤ θ₀ → |μ - kappaConst .d2| ≤ δ →
        2 * q < L → q ∣ L → 40 * w * R ≤ (q : ℝ) → w ^ 2 ≤ (l : ℝ) → (2 * (l : ℝ) + 6) * w ≤ R →
        2 ^ kc ∣ L → ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R →
        WideSpinScales L R w ς ζ θ kc ∧ 0 ≤ μ ∧
        ∀ {I : Region .d2 L} {κ : Type} [Fintype κ] (B : ExteriorBoxes l I)
          (s : Side I 1 ∅ ↥B.family κ) (K : Cells .d2 L R w) (O : Region .d2 L),
          ThickBoxes .d2 q Iᶜ →
          (∀ t : Sites .d2 L, ∀ j : Fin Dim.d2.toNat, ((planes .d2 I (cube q t) j).card : ℝ) ≤ 24) →
          ExceptionMap.Localized R w q O I →
          (∀ J J' : Region .d2 L, deepSites R w ζ I ⊆ layer J J' → layer J J' ⊆ Iᶜ →
            (SpinGrid.law w).mean (fun i => ∫ ω, sideWideCost s J J' R w ς ζ μ (freeRate .d2 l) kc
                (SpinGrid.spin w i) (s.nonfull K θ) (s.mNonfull K θ) B.family ω
                ∂readMeasure I 1 ∅ ↥B.family) ≤
              R ^ 2 * (∫ ω, sideWideStrip s R ζ ς kc ω ∂readMeasure I 1 ∅ ↥B.family) +
                ∑ z ∈ surfaceCubes .d2 q O, coldPrice s K q θ b z) ∧
          (∀ H : Region .d2 L, H ⊆ surfaceCubes .d2 q O →
            (∀ i, Integrable (hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H B.family)
              (readMeasure I 1 ∅ ↥B.family)) ∧
            (SpinGrid.law w).mean (fun i => ∫ ω, hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H
                B.family ω ∂readMeasure I 1 ∅ ↥B.family) ≤
              (∑ z ∈ H, hotAreaPrice s K q θ z) +
                ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z)

end SquareTJ.Wide.Local
