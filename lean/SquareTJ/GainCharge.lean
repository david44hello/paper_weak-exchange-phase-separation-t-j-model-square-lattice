-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainLineMark
import all HubbardDoping.Body.Bonds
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

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (κ : ℝ)

local notation "CI" => cellIdx l v
local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)

lemma bad_meas (x : T2 L) : MeasurableSet {η : Ω | badArea l v Y η κ x} := by
  have hw (i j : T2 L) :
      MeasurableSet {η : Ω | Mean.WeakPair (κ^2*(l:ℝ)^2) κ (cellIdx (d := 2) l v) Y η i j} :=
    (measurable_const_condition _).inter
      ((measurable_label_set i (fun B => (B.card:ℝ) ≤ κ^2*(l:ℝ)^2)).inter
        ((measurable_label_set j (fun B => (B.card:ℝ) ≤ κ^2*(l:ℝ)^2)).inter
          (measurableSet_le (measurable_angle_labels i j) measurable_const)))
  unfold badArea Mean.BadAt
  simp only [Set.setOf_exists]
  exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun w =>
    (measurable_const_condition _).inter ((measurable_const_condition _).inter
      (hw (CI z) (CI w)).compl)

def badLabel (F : Fam L) (x : T2 L) : ℝ :=
  if badArea l v Y ω κ x then ‖amplAt l v Y (F Y) ω x‖^2 else 0

lemma bad_integrable (F : Fam L) (hF : IsHoleFamily Y (F Y)) (x : T2 L) :
    Integrable (fun η => badLabel l v Y η κ F x) μ :=
  (restricted_ampl_integral (cellIdx l v) (insert x Y) (F Y x) (hF.2 x)
    (fun η => badArea l v Y η κ x) (bad_meas l v Y κ x)).1

def endpointCost (a : Fin 2) (gl gr u : T2 L → ℂ) : ℝ :=
  ∑ z, (‖gr (CI z) - gl (CI z)‖^2 + ‖lineG l v a gl gr z - u z‖^2)

/-- The mark cost in the line estimate, in terms of the endpoint variation,
the error in the line approximation, and the weight of bad walls. -/
theorem integrated_marks (hl : 5 ≤ l) (hL : 2*l ≤ L) (F : Fam L)
    (hf : ∀ Z, IsHoleFamily Z (F Z)) (a : Fin 2)
    (gl gr : Finset (T2 L) → Ω → T2 L → ℂ) (B : Finset (T2 L) → Ω → ℝ)
    (hi : ∀ Z, Integrable (B Z) μ)
    (hb : ∀ Z η, endpointCost l v a (gl Z η) (gr Z η) (amplAt l v Z (F Z) η) ≤ B Z η) :
    (∑ Z : Finset (T2 L), ∫ η, ∑ x, lineCharge l v Z η κ a (gl Z η) (gr Z η) x ∂μ) ≤
      24/l * ((∑ Z, ∫ η, B Z η ∂μ) + Mean.badMesh l κ v F) := by
  have hp (Z : Finset (T2 L)) :
      (∫ η, ∑ x, lineCharge l v Z η κ a (gl Z η) (gr Z η) x ∂μ) ≤
        24/l * ((∫ η, B Z η ∂μ) + ∑ x, ∫ η, badLabel l v Z η κ F x ∂μ) := by
    have hq := bad_integrable l v Z κ F (hf Z)
    have hs := integrable_finsetSum Finset.univ fun x _ => hq x
    rw [← integral_finsetSum _ fun x _ => hq x, ← integral_add (hi Z) hs, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun η => ?_)
      (((hi Z).add hs).const_mul _) (Filter.Eventually.of_forall fun η => ?_)
    · exact Finset.sum_nonneg fun x _ => by unfold lineCharge; split_ifs <;> positivity
    · refine (line_charge l v Z η κ a (gl Z η) (gr Z η) (amplAt l v Z (F Z) η) hl hL).trans ?_
      unfold linePrice
      rw [Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (hb Z η) le_rfl) (by positivity)
  refine (Finset.sum_le_sum fun Z _ => hp Z).trans (le_of_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  rfl

end SquareTJ.Large31
