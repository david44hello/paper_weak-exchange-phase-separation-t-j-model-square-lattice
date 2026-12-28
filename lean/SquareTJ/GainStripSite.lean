-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainStripIntegral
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

/-- Summing over translations saves one factor of l in the exceptional
weight of the cells with many flips near a wall. -/
theorem strip_site_sum (hl : 3 ≤ l) (hL : 2*l ≤ L) (hk : 0 < κ) (hg : IsHoleFamily Y g) :
    ∑ w : T2 L, ∫ η, stripBudget l w Y η κ r x g ∂μ ≤
      ((L:ℝ)^2 * 32 * r / (κ * (l:ℝ)^4)) *
        HubbardDoping.Spin.pairSum (boxAt (5*l) x \ insert x Y) (g x) := by
  let S := boxAt (5*l) x \ insert x Y
  let T := fun w a y => ∫ η, stripTerm l w Y η r x g y a ∂μ
  have h (w : T2 L) (a : Fin 2) (y : T2 L) :=
    strip_integral l w Y r x g hl (by omega) hg y a
  have hstep (w : T2 L) :
      (∫ η, stripBudget l w Y η κ r x g ∂μ) =
        1 / (κ * l) * ∑ a, ∑ y ∈ S, T w a y := by
    unfold stripBudget
    erw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum S fun y _ => (h w a y).1]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun a _ =>
      integral_finsetSum _ fun y _ => (h w a y).1)
  have ht (a : Fin 2) (y : T2 L) :
      ∑ w, T w a y ≤ (2*r/l : ℝ)*(L:ℝ)^2 * (8/(l:ℝ)^2 * nearbyCost l Y x g y) := by
    refine (Finset.sum_le_sum fun w _ => (h w a y).2).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (strip_mean l (by omega) hL r a y)
      (mul_nonneg (by positivity) (nearbyCost_nn ..))
  let P := HubbardDoping.Spin.pairSum S (g x)
  have ha (a : Fin 2) : (∑ w, ∑ y ∈ S, T w a y) ≤
      (2*r/l : ℝ)*(L:ℝ)^2 * (8/(l:ℝ)^2 * P) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun y _ => ht a y).trans (le_of_eq ?_)
    erw [← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl (fun w _ => hstep w), ← Finset.mul_sum, Finset.sum_comm, Fin.sum_univ_two]
  refine (mul_le_mul_of_nonneg_left (add_le_add (ha 0) (ha 1)) (by positivity)).trans (le_of_eq ?_)
  have hlr : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  change _ = _ * P
  field_simp
  ring

end SquareTJ.Large31
