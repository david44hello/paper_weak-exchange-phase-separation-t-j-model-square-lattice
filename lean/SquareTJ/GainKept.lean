-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainDense
public import SquareTJ.GainRegular
public import SquareTJ.GainTranslations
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
    (g : T2 L → Cfg (T2 L) → ℂ) (P : T2 L → ℕ → Prop)

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "A" => amplAt l v Y g
local notation "I" => cellIdx l v
local notation "fl" => Flipped l v

variable (F : Fam L) (b : ℕ) (κ δ : ℝ)

lemma kept_nn (D B : Region .d2 L) (u : FlipAmp L) : 0 ≤ keptForm b κ D B u := by
  unfold keptForm denseForm regularForm
  apply add_nonneg
  · split_ifs
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact Finset.sum_nonneg fun _ _ => by positivity | exact le_rfl
    · exact le_rfl
  · split_ifs
    · refine Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      · exact le_rfl
    · exact le_rfl

def avgG (Y : Finset (T2 L)) := ∫ ω, gradP b l v Y (useCell l v Y κ) (F Y) ω ∂μ
def avgR (Y : Finset (T2 L)) := ∫ ω, restP l v Y (useCell l v Y κ) (F Y) ω ∂μ

lemma avgG_nn : 0 ≤ avgG l v F b κ Y :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    by split_ifs <;> positivity

lemma avgR_nn : 0 ≤ avgR l v F κ Y :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)

/-- Comparison of the exact cell observables with the two terms retained
in the kinetic decomposition. -/
theorem kept_le (hl : 1 ≤ l) (hb : 1 ≤ b) (hL : 8*b+4 ≤ L)
    (hf : ∀ Y, IsHoleFamily Y (F Y)) :
    crowdEnergy l v F + (∫ ω, fullObs (keptForm b κ) l v F ω ∂μ) ≤
      ∑ Z, (avgR l v F κ Z + avgG l v F b κ Z) := by
  have he (Z : Finset (T2 L)) := paid_integral l v Z (F Z) (hf Z) (by omega) κ
  have hi (Z : Finset (T2 L)) := (energy_split b l v Z (useCell l v Z κ) (F Z)
    hb hl hL (hf Z) 0 le_rfl zero_le_one).2.2.1
  have hd := integrable_finsetSum Finset.univ fun Z _ => (he Z).1
  have hj := integrable_finsetSum Finset.univ fun Z _ => hi Z
  have hq : ∫ ω, fullObs (keptForm b κ) l v F ω ∂μ ≤
      ∫ ω, ((∑ Z, paidSum l v Z (F Z) κ ω) +
        ∑ Z, gradP b l v Z (useCell l v Z κ) (F Z) ω) ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) (hd.add hj)
      (Filter.Eventually.of_forall fun ω => ?_)
    · exact Finset.sum_nonneg fun _ _ => kept_nn b κ _ _ _
    · simp only [Pi.add_apply, fullObs, keptForm, Finset.sum_add_distrib]
      exact add_le_add (dense_le l v F κ ω (by omega)) (regular_le l v F κ ω b)
  rw [integral_add hd hj,integral_finsetSum _ fun Z _ => (he Z).1,
    integral_finsetSum _ fun Z _ => hi Z] at hq
  refine (add_le_add le_rfl hq).trans (le_of_eq ?_)
  rw [← add_assoc, Finset.sum_add_distrib]
  refine congrArg (· + _) ?_
  change (∑ Z, ∑ a, ∑ x, crowdEdge l v Z (F Z) a x) + _ = _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Z _ => (he Z).2

end SquareTJ.Large31
