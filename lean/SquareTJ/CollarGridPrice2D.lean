-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.CollarCellCases2D
public import SquareTJ.CollarCellAssembly2D
import Mathlib

/-! # The one-body replacement on the grid of the main theorem -/

@[expose] public section
noncomputable section
namespace SquareTJ.Collar2D
open WeakExchange WeakExchange.TruncatedPair
open HubbardCoexistence HubbardFerro HubbardSurface HotCubes HotNearQ
open ExceptionMap TruncatedPair

namespace TruncatedPair

/-- The universal part is fixed before w. Neither the bad-cell factor
nor the per-volume torus error enters this choice. -/
def areaPrice :=
  max (max 24 (hotNearFactorConst .d2))
    (max commonPrice (commonPrice * (nearHotCellsConst .d2 * 10)))

theorem cell_estimate : CellEstimate := by
  have hc : 24 ≤ areaPrice := (le_max_left _ _).trans (le_max_left _ _)
  have hc' : hotNearFactorConst .d2 ≤ areaPrice :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hbase : commonPrice ≤ areaPrice := (le_max_left _ _).trans (le_max_right _ _)
  have hhot : commonPrice * (nearHotCellsConst .d2 * 10) ≤ areaPrice :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨areaPrice,hc,hc',?_⟩
  intro w hw ζ hζ hzw hz
  have hw' := hc.trans hw
  obtain ⟨η₀,δ,r,he,hδ,hr,hfull⟩ := FullKeep.cell_thresholds .d2 hw'
    (by norm_num : (0:ℝ) < 1/32) (by norm_num) hζ hzw
  let k := hotSimpleConst .d2 (1/32) ζ 16
  have hk : 0 < k := by
    unfold k hotSimpleConst
    positivity
  refine ⟨min η₀ (min (1/4) k⁻¹),δ,by positivity,hδ,?_⟩
  intro η _ he'
  obtain ⟨hee,hk'⟩ := le_min_iff.mp he'
  have hη : 2*η < 1 := by linarith only [(le_min_iff.mp hk').1]
  let B := specialPrice w (1/32) ζ
  have hB : 0 ≤ B := specialPrice_nonneg (by linarith) _ _
  refine ⟨9*B,max r 2,by positivity,hr.trans (le_max_left _ _),?_⟩
  intro R μ L q kc _ hR hrζ hwR hq hd h2q hμ hμ' hsc K hK hK₀ O I H hi hH hp hloc p
  obtain ⟨hr',hR'⟩ := max_le_iff.mp hR
  have hb := hfull hr' hq h2q hee hμ' hsc
  have h40 : 40*w*R ≤ q := by linarith only [hwR,hq]
  refine ⟨reference K η p,fun i => ?_⟩
  refine le_trans ?_ (sum_allowance_le_cellBudget K hR' hw' h40 hd h2q hη hK hK₀ hi hloc hp hH
    p (reference K η p) i commonPrice_pos.le hB hbase hhot (le_refl _))
  exact Finset.sum_le_sum fun z ha => cell_le_allowance K hsc hz hzw hrζ hμ.le
    (le_min_iff.mp hk').2 hb h2q hq hd hK hK₀ hi hp H p i ha

/-- Proposition 15.1 as used in the contour construction. This is the
complementary snapped law for unions of the original grid cubes. -/
theorem grid_replacement (α : ℝ) : Exterior.GridReplacement α :=
  grid_of_draw (draw_of_cell_estimate cell_estimate α)

end TruncatedPair

end SquareTJ.Collar2D
