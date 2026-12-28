-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainMesh
public import SquareTJ.GainTransport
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

/-- Condition for a site to be isolated in a cell D with flip set B. -/
def alone (b : ℕ) (D B Y : Region .d2 L) (x : Sites .d2 L) : Prop :=
  ∀ z : Sites .d2 L, torusMaxDist x z ≤ 2*b → z ∈ D ∧ z ∉ Y ∧ (z ≠ x → z ∉ B)

def flipMean (B : Region .d2 L) (u : FlipAmp L) (Y : Region .d2 L) (a : Fin 2)
    (x : Sites .d2 L) : ℂ :=
  (u (insert x B) Y (x + (Pi.single a 1 : Sites .d2 L)) + u (insert x B) Y (x - (Pi.single a 1 : Sites .d2 L))) / 2

/-- The dense term uses both orientations of a bond. -/
def denseForm (κ : ℝ) : CellForm L := fun D B u =>
  if B ⊆ D ∧ 4 * κ^2 * (D.card : ℝ) < (B.card : ℝ) then
    ∑ Y : Region .d2 L, if (Y ∩ D).card = 0 then
      ∑ e ∈ bonds .d2 L D, (1/2:ℝ) *
        ‖u (B.map (Equiv.swap e.1 e.2).toEmbedding) Y e.2 - u B Y e.1‖^2 else 0
  else 0

/-- The regular term accounts for the additional flip in the threshold. -/
def regularForm (b : ℕ) (κ : ℝ) : CellForm L := fun D B u =>
  if B ⊆ D ∧ (B.card : ℝ) + 1 ≤ 4 * κ^2 * (D.card : ℝ) then
    ∑ Y : Region .d2 L, if (Y ∩ D).card = 0 then
      ∑ a : Fin 2, ∑ y ∈ D, if y ∉ B ∧ y + (Pi.single a 1 : Sites .d2 L) ∉ B ∧
          alone b D B Y y ∧ alone b D B Y (y + (Pi.single a 1 : Sites .d2 L)) then
        ‖flipMean B u Y a (y + (Pi.single a 1 : Sites .d2 L)) - flipMean B u Y a y‖^2 else 0
    else 0
  else 0

def keptForm (b : ℕ) (κ : ℝ) : CellForm L := fun D B u =>
  denseForm κ D B u + regularForm b κ D B u

omit [NeZero p] in
lemma kept_empty (b : ℕ) (κ : ℝ) (B : Region .d2 L) (u : FlipAmp L) :
    keptForm b κ ∅ B u = 0 := by
  simp [keptForm, denseForm, regularForm, bonds]

omit [NeZero p] in
lemma kept_zero (b : ℕ) (κ : ℝ) (D B : Region .d2 L) :
    keptForm b κ D B 0 = 0 := by
  simp [keptForm, denseForm, regularForm, flipMean]

lemma kept_compact (b : ℕ) (κ : ℝ) (P : PartDraw .d2 L p l)
    (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    compactObs (keptForm b κ) P χ φ ω =
      partDenseKinetic p l P κ χ φ ω + partRegularFlipG p l b P κ χ φ ω := by
  unfold compactObs keptForm
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold denseForm partDenseKinetic compactAmp
    simp only [changeB_self]
    rfl
  · unfold regularForm partRegularFlipG
    refine Finset.sum_congr rfl fun J _ => ?_
    dsimp only
    refine if_congr Iff.rfl (Finset.sum_congr rfl fun Y _ => ?_) rfl
    refine if_congr Iff.rfl (Finset.sum_congr rfl fun a _ => ?_) rfl
    refine Finset.sum_congr rfl fun y _ => ?_
    exact if_congr Iff.rfl rfl rfl

def meshX [Mesh] (l b : ℕ) (v : T2 L) (F : Fam L) : ℝ :=
  let κ := (Real.log (l : ℝ))⁻¹ ^ 3
  crowdEnergy l v F +
    ∫ ω, fullObs (keptForm b κ) l v F ω ∂allMeasure (T2 L) (T2 L)

/-- Exact remainder on the jittered mesh, including the contribution of
the crowded cells, with the original coefficient and threshold. -/
theorem X_mesh (hL : 3 ≤ L) (hp : CellParams L p l) (hl : 2*l ≤ L) (b : ℕ)
    (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) :
    partRemainderXMean2D p l b χ φ =
      (uniformLaw (PartDraw .d2 L p l)).mean (fun P =>
        @meshX L _ (drawMesh hp P) l b (drawV hp P) (CrudeGrad.cutSector χ φ)) := by
  let κ := (Real.log (l : ℝ))⁻¹ ^ 3
  refine congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => ?_)
  unfold meshX
  dsimp only
  refine congrArg₂ (· + ·) (crowded_mesh hL hp hl P χ φ) ?_
  refine Eq.trans ?_ (obs_transport (keptForm b κ) (kept_empty b κ) (kept_zero b κ)
    hp hl P χ φ).symm
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (kept_compact b κ P χ φ ω).symm)

end SquareTJ.Large31
