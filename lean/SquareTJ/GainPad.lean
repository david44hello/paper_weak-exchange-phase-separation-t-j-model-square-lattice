-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Large31Form
public import SquareTJ.Large31Bridge
public import SquareTJ.CrudeGradLongCut
public import WeakExchange.FlexPad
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

/-- Unnormalized amplitude with the complex cut-off on one hole. -/
lemma cut_ampl (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (Y : Region .d2 L) (x : Sites .d2 L) :
    ampl (partCellOf P) (insert x Y) ω (CrudeGrad.cutSector χ φ Y x) =
      partAmp P (waveToComplex φ) χ ω Y x := by
  unfold partAmp partLabelAmp CrudeGrad.cutSector CrudeApply.sector
  by_cases hx : x ∈ Y
  · simp [amp, hx, ampl]
  · simp only [amp, ite_eq_right hx, ampl, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring!

abbrev cellPad (p L : ℕ) : CellIndex .d2 p → Sites .d2 L := padCellIdx (d := 2) (m := p) L

lemma cellPad_inj (hp : CellParams L p l) : Function.Injective (cellPad p L) :=
  padCellIdx_injective (d := 2) (valid_of hp)

lemma padded_amplitude (hp : CellParams L p l) (hl : 2*l ≤ L)
    (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (b : Pad.Extra (cellPad p L) → Label (Sites .d2 L))
    (Y : Region .d2 L) (x : Sites .d2 L) :
    @amplAt (drawMesh hp P) 2 L _ l (drawV hp P) Y (CrudeGrad.cutSector χ φ Y)
      (Pad.join (cellPad_inj hp) (ω,b)) x =
      if Pad.Good b then partAmp P (waveToComplex φ) χ ω Y x else 0 := by
  have h : @cellIdx (drawMesh hp P) 2 L l (drawV hp P) = cellPad p L ∘ partCellOf P :=
    funext (draw_cellIdx hp hl P)
  unfold amplAt
  rw [h]
  erw [Pad.ampl_join (cellPad_inj hp) (partCellOf P) (insert x Y) ω b (CrudeGrad.cutSector χ φ Y x),
    cut_ampl]

lemma padded_direction (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (b : Pad.Extra (cellPad p L) → Label (Sites .d2 L)) :
    @cbar (drawMesh hp P) L l (drawV hp P) (Pad.join (cellPad_inj hp) (ω,b)) =
      partLabelSpinor P ω := by
  funext x i
  unfold cbar partLabelSpinor
  rw [draw_cellIdx hp hl P]
  exact congrArg (fun w : Label (Sites .d2 L) => conj (dirVec w.1 i))
    (Pad.join_left (cellPad_inj hp) ω b (partCellOf P x))

def meshForm [Mesh] (W : Window) (l : ℕ) (v : T2 L) (F : Fam L) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ Y, torQbar W.δ W.n W.s (cbar l v ω)
    (fun x i => cbar l v ω x i * amplAt l v Y (F Y) ω x)

def meshQ [Mesh] (W : Window) (l : ℕ) (v : T2 L) (F : Fam L) : ℝ :=
  ∫ ω, meshForm W l v F ω ∂allMeasure (T2 L) (T2 L)

omit [NeZero p] in
lemma torQbar_zero (W : Window) (u : T2 L → Fin 2 → ℂ) :
    torQbar W.δ W.n W.s u (fun _ _ => 0) = 0 := by
  simpa using torQbar_mul W.δ W.n W.s u u 0

/-- On a jittered grid the measured form is the same integral with the
labels indexed by the whole torus, including the unused indices. -/
theorem measured_mesh (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (W : Window) (hα : W.α = alphaMin2D) (R : ℝ) (χ : Sites .d2 L → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) (φ : Wave .d2 L) :
    (∫ ω, partSpinLabelWeight P (waveToComplex φ) ω * (Absorb.scalePair (partRawPair P (waveToComplex φ) ω) χ hχ).qbar W R Finset.univ
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      R^2 * @meshQ L _ (drawMesh hp P) W l (drawV hp P) (CrudeGrad.cutSector χ φ) := by
  unfold meshQ
  rw [← integral_const_mul]
  symm
  refine (Pad.transport (V := Sites .d2 L) (cellPad_inj hp) _ _ ?_).2
  intro ω b
  erw [weight_qbar_part W hα R P (waveToComplex φ) χ hχ ω]
  unfold meshForm
  erw [padded_direction hp hl P ω b]
  by_cases h : Pad.Good b
  · rw [ite_eq_left h]
    refine congrArg (R^2 * ·) (Finset.sum_congr rfl fun Y _ => ?_)
    refine congrArg (torQbar W.δ W.n W.s (partLabelSpinor P ω)) ?_
    funext x i
    erw [padded_amplitude hp hl P χ φ ω b Y x, ite_eq_left h]
  · rw [ite_eq_right h]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun Y _ => ?_)
    refine Eq.trans ?_ (torQbar_zero W (partLabelSpinor P ω))
    refine congrArg (torQbar W.δ W.n W.s (partLabelSpinor P ω)) ?_
    funext x i
    erw [padded_amplitude hp hl P χ φ ω b Y x, ite_eq_right h, mul_zero]

end SquareTJ.Large31
