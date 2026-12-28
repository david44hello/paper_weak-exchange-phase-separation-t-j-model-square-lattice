-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainCrowd
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.Absorb WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable {L p l : ℕ} [NeZero L] [NeZero p]
/-- Energy in physical units equals the kinetic energy of the family minus
the mean of the unnormalized quadratic form, both multiplied by R². -/
theorem D_mesh (hL : 3 ≤ L) (hp : CellParams L p l) (hl : 2*l ≤ L)
    (W : Window) (hα : W.α = alphaMin2D) (R : ℝ) (χ : Sites .d2 L → ℝ)
    (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1) (φ : Wave .d2 L) :
    D_chi p l W R χ hχ φ =
      R^2 * (kinG (CrudeGrad.cutSector χ φ) -
        (uniformLaw (PartDraw .d2 L p l)).mean (fun P =>
          @meshQ L _ (drawMesh hp P) W l (drawV hp P) (CrudeGrad.cutSector χ φ))) := by
  unfold D_chi partSingleMean2D Absorb.weightedKinetic
  erw [mul_sub, CrudeGrad.kinG_cut hL χ φ, ← Law.mean_scale]
  exact congrArg (_ - ·) (congrArg (uniformLaw (PartDraw .d2 L p l)).mean
    (funext fun P => measured_mesh hp hl P W hα R χ hχ φ))

def crowdEnergy [Mesh] (l : ℕ) (v : T2 L) (F : Fam L) : ℝ :=
  ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L,
    if cellIdx l v x = cellIdx l v (x + ee a) ∧
      (Y ∩ fullCell l v (cellIdx l v x)).card ≠ 0 then sqn (hopVec (F Y) a x) else 0

lemma full_draw (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (x : Sites .d2 L) : @fullCell (drawMesh hp P) 2 L _ l (drawV hp P)
      (@cellIdx (drawMesh hp P) 2 L l (drawV hp P) x) = partCell P (partCellOf P x) := by
  ext y
  unfold fullCell
  erw [Finset.mem_filter, draw_same_cell hp hl P, partCellOf_eq_iff hp hl P]
  simp
  rfl

theorem crowded_mesh (hL : 3 ≤ L) (hp : CellParams L p l) (hl : 2*l ≤ L)
    (P : PartDraw .d2 L p l) (χ : Sites .d2 L → ℝ) (φ : Wave .d2 L) :
    partCrowdedKinetic p l P χ φ =
      @crowdEnergy L _ (drawMesh hp P) l (drawV hp P) (CrudeGrad.cutSector χ φ) := by
  rw [CrudeSinglet.partCrowdedKinetic_eq]
  simp_rw [crowded_steps hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (partCellOf P x)]
  · erw [full_draw hp hl P x]
    refine if_congr ?_ rfl rfl
    erw [draw_same_cell hp hl P x (x + Pi.single a 1)]
    have hx := mem_partCell_partCellOf hp hl P x
    exact ⟨fun h => ⟨((partCellOf_eq_iff hp hl P _ _).mpr h.2.1).symm,h.2.2⟩,
      fun h => ⟨hx,(partCellOf_eq_iff hp hl P _ _).mp h.1.symm,h.2⟩⟩
  · intro J _ hne
    exact ite_eq_right fun h => hne ((partCellOf_eq_iff hp hl P x J).mpr h.1).symm
  · simp

end SquareTJ.Large31
