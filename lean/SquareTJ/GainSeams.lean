-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainVariation
public import SquareTJ.GainWallBudget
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

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


local notation "μ" => allMeasure (T2 L) (T2 L)
variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}


def exceptionRow (l r : ℕ) (κ : ℝ) (F : Fam L) : RowFn L := fun v Y ω =>
  ∑ x, (badLabel l v Y ω κ F x + stripBudget l v Y ω κ r x (F Y))

theorem exception_cover {r : ℕ} {D : ℝ} (hl : 5 ≤ l) (hL : 2*l ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (F Y))
    (h : ∑ v, wallBudget l v κ r F ≤ (L:ℝ)^2 * D) :
    Covers (exceptionRow l r κ F) D := by
  have hi (v Y x) := bad_integrable l v Y κ F (hf Y) x
  have hj (v Y x) := budget_integrable l v Y κ r x (F Y) (by omega) (by omega) (hf Y)
  refine ⟨_,fun _ _ _ => le_rfl,fun v Y =>
    integrable_finsetSum _ fun x _ => (hi v Y x).add (hj v Y x),?_⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) h
  unfold wallBudget Mean.badMesh stripTotal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  unfold exceptionRow
  erw [integral_finsetSum _ fun x _ => (hi v Y x).add (hj v Y x),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => integral_add (hi v Y x) (hj v Y x)

theorem marks_cover {A E D : ℝ} (hl : 5 ≤ l) (hL : 2*l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (ha : Covers (amount (bothAt b l K θ κ F) Bill.change) A)
    (he : Covers (amount (bothAt b l K θ κ F) Bill.error) E)
    (hw : Covers (exceptionRow l (8*b+4) κ F) D) :
    Covers (amount (bothAt b l K θ κ F) Bill.mark) (24/l * (A+E+2*D)) := by
  refine (((ha.add he).add (hw.scale (show (0:ℝ) ≤ 2 by norm_num))).scale
    (show (0:ℝ) ≤ 24/l by positivity)).weaken ?_ le_rfl
  intro v Y ω
  have h (a : Fin 2) := wall_charge l v Y ω κ (8*b+4) hl hL hk hk1 a
    (gl31 b l K θ κ v Y (F Y) ω a) (gr31 b l K θ κ v Y (F Y) ω a) F
  refine le_trans (Finset.sum_le_sum fun (a : Fin 2) (_ : a ∈ Finset.univ) => h a) (le_of_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold amount bothAt Bill.both
  dsimp only
  rw [← Finset.sum_add_distrib (f := fun a => (billAt b l K θ κ F v Y ω a).change)]
  refine congrArg (fun z => (24:ℝ)/l * (z + 2 * exceptionRow l (8*b+4) κ F v Y ω))
    (Finset.sum_congr rfl fun a _ => ?_)
  unfold endpointCost
  rw [Finset.sum_add_distrib]
  rfl

end SquareTJ.Large31
