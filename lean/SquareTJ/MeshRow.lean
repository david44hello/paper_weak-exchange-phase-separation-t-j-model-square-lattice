-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.MeshPoint
public import SquareTJ.MeshEnergyCover
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory WeakExchange CellSurface
open SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin WeakExchange.Flex
open HubbardPlane (T2 ee)
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open SquareTJ.Large31
open Classical
open scoped BigOperators
variable {L : ℕ} [NeZero L]
variable [Mesh] {l : ℕ} {κ : ℝ} (F : Fam L) (a : Fin 2)

/-- Recombine the seven terms with their actual coefficients. -/
theorem row_cover (s : ℕ) (hl : 8 ≤ l) (hL : 2*l < L) (hk : 0 < κ) (hk1 : κ ≤ 1)
    {k j n w e m r : ℝ}
    (hf : Covers (freeCost F a l) k) (hj : Covers (jumpCost F a l κ) j)
    (hn : Covers (wallStepCost F a l) n) (hw : Covers (weakCost F a l κ) w)
    (he : Covers (edgeCost F a l κ) e) (hm : Covers (markCost F l κ) m)
    (hr : Covers (wallSizeCost F a l) r) :
    Covers (fun v Y ω => rowE (dat F a l κ v Y ω) s Finset.univ)
      (k + j + 2*n + 1/l*(w+2*e) + 1/s*m + 1/(s*l)*((l : ℝ)^2*j+2*r)) := by
  have h1 := (hf.add hj).add (hn.scale (show (0:ℝ) ≤ 2 by norm_num))
  have h2 := (hw.add (he.scale (show (0:ℝ) ≤ 2 by norm_num))).scale
    (show (0:ℝ) ≤ 1 / (l : ℝ) by positivity)
  have h3 := hm.scale (show (0:ℝ) ≤ 1 / (s : ℝ) by positivity)
  have h4 := ((hj.scale (sq_nonneg (l : ℝ))).add (hr.scale (show (0:ℝ) ≤ 2 by norm_num))).scale
    (show (0:ℝ) ≤ 1 / ((s:ℝ)*l) by positivity)
  refine (((h1.add h2).add h3).add h4).weaken ?_ le_rfl
  intro v Y ω
  unfold rowE rowE1 rowE2 rowEh
  erw [Finset.sum_add_distrib, ← Finset.mul_sum, free_exact F a v Y ω (by omega) hL κ,
    jump_exact F a v Y ω l κ, weak_exact F a v Y ω l κ]
  refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (wall_step_le F a v Y ω hl hL hk hk1)) ?_) le_rfl) ?_
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (edge_step_le F a v Y ω (by omega) hL.le κ)) (by change (0:ℝ) ≤ 1 / (l:ℝ); positivity)
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (wall_size_le F a v Y ω hl hk hk1)) (by change (0:ℝ) ≤ 1 / ((s:ℝ)*l); positivity)

end SquareTJ.CrudeGrad
