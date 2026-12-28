-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainStripTotal
public import SquareTJ.GainWallCharge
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
open Mean

local notation "Ω" => (T2 L → Label (T2 L))
local notation "μ" => allMeasure (T2 L) (T2 L)
local notation "CS" => Body.cellSites (cellIdx (d := 2) l v)

variable (r : ℕ) (x : T2 L) (g : T2 L → Cfg (T2 L) → ℂ)

/-- Integrated mark cost for the wall and strip tests together. The
approximating directions only enter through an integrable upper bound. -/
theorem integrated_wall (hl : 5 ≤ l) (hL : 2*l ≤ L) (hk : 0 < κ) (hk1 : κ ≤ 1/4)
    (F : Fam L) (hf : ∀ Z, IsHoleFamily Z (F Z)) (a : Fin 2)
    (gl gr : Finset (T2 L) → Ω → T2 L → ℂ) (B : Finset (T2 L) → Ω → ℝ)
    (hi : ∀ Z, Integrable (B Z) μ)
    (hb : ∀ Z η, endpointCost l v a (gl Z η) (gr Z η) (amplAt l v Z (F Z) η) ≤ B Z η) :
    (∑ Z : Finset (T2 L), ∫ η, ∑ z, wallCharge l v Z η κ r z a (gl Z η) (gr Z η) ∂μ) ≤
      24/l * ((∑ Z, ∫ η, B Z η ∂μ) + (badMesh l κ v F + stripTotal l v κ r F)) := by
  have hp (Z : Finset (T2 L)) :
      (∫ η, ∑ z, wallCharge l v Z η κ r z a (gl Z η) (gr Z η) ∂μ) ≤
        24/l * ((∫ η, B Z η ∂μ) + ((∑ z, ∫ η, badLabel l v Z η κ F z ∂μ) +
          ∑ z, ∫ η, stripBudget l v Z η κ r z (F Z) ∂μ)) := by
    have hq := bad_integrable l v Z κ F (hf Z)
    have ht (z : T2 L) := budget_integrable l v Z κ r z (F Z) (by omega) (by omega) (hf Z)
    have hs := integrable_finsetSum Finset.univ fun z _ => hq z
    have hu := integrable_finsetSum Finset.univ fun z _ => ht z
    erw [← integral_finsetSum _ fun z _ => hq z, ← integral_finsetSum _ fun z _ => ht z,
      ← integral_add hs hu, ← integral_add (hi Z) (hs.add hu), ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun η => ?_)
      (((hi Z).add (hs.add hu)).const_mul _) (Filter.Eventually.of_forall fun η => ?_)
    · exact Finset.sum_nonneg fun z _ => by unfold wallCharge; split_ifs <;> positivity
    · refine (wall_charge l v Z η κ r hl hL hk hk1 a (gl Z η) (gr Z η) F).trans ?_
      rw [Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (hb Z η) le_rfl) (by positivity)
  refine (Finset.sum_le_sum fun Z _ => hp Z).trans (le_of_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
  rfl

end SquareTJ.Large31
