-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CrudeGradLongCellDraw
import Mathlib

/-!
# Lemma 5.2 in the mean over the partition, for the whole torus (`CrudeGradLongDefs`)

`LongMean` replaces `LongBound`. The shift of the surface and the partition are independent, so
the mean over the partition can be taken after the layer next to the surface is estimated with the
shift alone. The cut-off `χ` acts on the amplitude of one hole, not on the state: with more than
one hole `χ f` is not a state. Its slope is `1 / q`, and `n / q²` is small enough.
The kinetic energy of `f` near the support of `χ` pays for the holes that are close to another
hole (`Crude.sum_closeHoleWt_le`). That estimate needs a state, so it is used for `f` itself.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexConjugate BigOperators

variable {L : ℕ} [NeZero L] {p l : ℕ} [NeZero p]

/-- The amplitude of one hole, times the cut-off. -/
def cutSector (χ : Sites .d2 L → ℝ) (f : Wave .d2 L) (Y : Region .d2 L) :
    CrudeApply.Sector .d2 L :=
  fun x => (χ x : ℂ) • CrudeApply.sector (waveToComplex f) Y x

/-- `fullDiff` for the amplitude with the cut-off. -/
def cutDiff (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (x y : Sites .d2 L) : ℝ :=
  ∑ Y : Region .d2 L, ∫ ω, ∑ j : Fin 2,
    ‖fullField P Y (cutSector χ f Y) ω x j - fullField P Y (cutSector χ f Y) ω y j‖ ^ 2
    ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)

/-- **Lemma 5.2 in the mean over the partition**, on the whole torus, for one distance `s`. -/
def LongMean : Prop :=
  ∃ C₃ C : ℝ, 1 ≤ C₃ ∧ 0 < C ∧ ∃ l₀ : ℕ, ∀ (l s p L : ℕ) [NeZero L] [NeZero p],
    l₀ ≤ l → C₃ * l ≤ s → C₃ * s ≤ L → CellParams L p l →
    ∀ χ : Sites .d2 L → ℝ, (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (f : Wave .d2 L) (a : Fin Dim.d2.toNat),
      (uniformLaw (PartDraw .d2 L p l)).mean
          (fun P => ∑ z, cutDiff P χ f (z + axis a s) z) ≤
        C * (s : ℝ) ^ 2 *
          ((1 + (l : ℝ) ^ ((1 : ℝ) / 10) * (l : ℝ) ^ 2 / s) *
              ((∑ e ∈ bonds .d2 L Finset.univ,
                Absorb.weightedOrdCost (stdSign _) χ e.1 e.2 f) +
              kinetic .d2 (thicken .d2 (C₃ * l) (Finset.univ.filter fun x => χ x ≠ 0)) f) +
            (1 / ((s : ℝ) * (l : ℝ) ^ 3) + 1 / (l : ℝ) ^ 5) * Absorb.weightedOccupation χ f)

lemma cutDiff_nonneg (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (f : Wave .d2 L)
    (x y : Sites .d2 L) : 0 ≤ cutDiff P χ f x y :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Where the cut-off is one, it does not occur. -/
lemma cutDiff_eq (P : PartDraw .d2 L p l) {χ : Sites .d2 L → ℝ} (f : Wave .d2 L)
    {x y : Sites .d2 L} (hx : χ x = 1) (hy : χ y = 1) :
    cutDiff P χ f x y = fullDiff P f x y := by
  simp only [cutDiff, fullDiff, fullField, cutSector, hx, hy, Complex.ofReal_one, one_smul]

end SquareTJ.CrudeGrad
