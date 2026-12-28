-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainObs
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable {L p l : ℕ} [NeZero L] [NeZero p]

lemma padded_fullAmp (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (b : Pad.Extra (cellPad p L) → Label (Sites .d2 L)) (J : CellIndex .d2 p) :
    @fullAmp L _ (drawMesh hp P) l (drawV hp P) (CrudeGrad.cutSector χ φ)
      (Pad.join (cellPad_inj hp) (ω,b)) (cellPad p L J) =
        if Pad.Good b then compactAmp P χ φ ω J else 0 := by
  funext B Y x
  unfold fullAmp
  erw [changeB_join, padded_amplitude hp hl]
  split_ifs <;> rfl

/-- Transport an observable depending on any changes of the flipped set of
one cell. Empty cells give zero and so do identically vanishing amplitudes. -/
theorem obs_transport (G : CellForm L)
    (hD : ∀ B u, G ∅ B u = 0) (hA : ∀ D B, G D B 0 = 0)
    (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) :
    (∫ ω, @fullObs L _ (drawMesh hp P) G l (drawV hp P) (CrudeGrad.cutSector χ φ) ω
      ∂allMeasure (T2 L) (T2 L)) =
    ∫ ω, compactObs G P χ φ ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) := by
  refine (Pad.transport (V := Sites .d2 L) (cellPad_inj hp) _ _ ?_).2
  intro ω b
  unfold fullObs
  erw [← (Pad.indices (cellPad_inj hp)).sum_comp, Fintype.sum_sum_type]
  have h0 : (∑ k : Pad.Extra (cellPad p L),
      G (@fullCell (drawMesh hp P) 2 L _ l (drawV hp P) k.val)
        (Pad.join (cellPad_inj hp) (ω,b) k.val).2
        (@fullAmp L _ (drawMesh hp P) l (drawV hp P) (CrudeGrad.cutSector χ φ)
          (Pad.join (cellPad_inj hp) (ω,b)) k.val)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    erw [unused_name hp hl P k, hD]
  erw [h0, add_zero]
  unfold compactObs
  have hi {ι : Type} [Fintype ι] (H : ι → ℝ) :
      (if Pad.Good b then ∑ i, H i else 0) = ∑ i, if Pad.Good b then H i else 0 := by
    by_cases hb : Pad.Good b <;> simp [hb]
  rw [hi]
  refine Finset.sum_congr rfl fun J _ => ?_
  change G (@fullCell (drawMesh hp P) 2 L _ l (drawV hp P) (cellPad p L J))
    (Pad.join (cellPad_inj hp) (ω,b) (cellPad p L J)).2
    (@fullAmp L _ (drawMesh hp P) l (drawV hp P) (CrudeGrad.cutSector χ φ)
      (Pad.join (cellPad_inj hp) (ω,b)) (cellPad p L J)) = _
  erw [full_name hp hl P J, Pad.join_left, padded_fullAmp hp hl P χ φ ω b J]
  split_ifs <;> first | rfl | exact hA _ _

end SquareTJ.Large31
