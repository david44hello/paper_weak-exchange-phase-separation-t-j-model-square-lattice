-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainResidual
public import SquareTJ.GainSizeLimit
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


theorem residual_mesh : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (b l K : ℕ) (θ δ A T : ℝ) (F : Fam L) (W : Window),
    0 ≤ A → 0 ≤ T → kinG F ≤ T → 1 ≤ b → 8*b+4 ≤ L → (∀ Y, IsHoleFamily Y (F Y)) →
    0 < δ → δ ≤ 1/4 → 1 ≤ δ^3 * W.n → 1 ≤ W.n → 1 ≤ W.s → W.δ = 1/16 →
    5 ≤ l → 0 < wallK l → wallK l ≤ (δ/4)^2 → (l:ℝ)/(δ/4)^4 ≤ W.s →
    2^(W.n+3)*W.s ≤ L → 5*l ≤ L →
    Covers (amount (bothAt b l K θ (wallK l) F) Bill.noise) ((δ/4)^3*W.s*l*T) →
    ∑ v, wallBudget l v (wallK l) (8*b+4) F ≤ (L:ℝ)^2 * (δ/4*W.s*l*T) →
    Residual (bothAt b l K θ (wallK l) F) A (δ/4) l W.s T
      (volumeMean (fun v => internal l v F b δ)) →
    ∑ v, (meshQ W l v F - internal l v F b δ) ≤
      (L:ℝ)^2 * (priceConstant A C * δ * T) := by
  obtain ⟨C,hC,h⟩ := mesh_le_cost
  refine ⟨C,hC,?_⟩
  intro _ L _ b l K θ δ A T F W ha ht hkt hb hbl hf hd hd1 hn hn1 hs hδ hl hk hk1 hls hL h5 hN hW hres
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hsr : (0:ℝ) < W.s := by exact_mod_cast hs
  have hd0 : 0 < δ/4 := by positivity
  have hd2 : δ/4 ≤ 1 := by linarith
  have hκ : wallK l ≤ 1/4 := hk1.trans (by nlinarith)
  have hls' : (l:ℝ) ≤ δ/4 * W.s := by
    rw [div_le_iff₀ (by positivity)] at hls
    exact hls.trans (by rw [mul_comm]; gcongr; exact pow_le_of_le_one hd0.le hd2 (by norm_num))
  have hi := (internal_mean_le (by omega : 1 ≤ l) hb hbl hf hd hd1).trans hkt
  obtain ⟨e,j,he,hj,hij,hp⟩ := pay_residual hl (by omega) hk hκ ha hd2 hls' ht hi hf hres hN hW
  have hQ := h L b l K θ (wallK l) δ F W _ hd hd1 hn hn1 hs hδ hl hk hk1 hls hL
    (by omega) (three_cells (by omega) h5) hp
  have hC0 : 0 ≤ C := by linarith
  have hcost := cost_limit hd0 hd2 hC0 ha hlr hsr hls' hk.le hk1 ht he hj hi hij
  have hr := hQ.trans (mul_le_mul_of_nonneg_left hcost (sq_nonneg _))
  rw [mul_add,volume_cancel] at hr
  rw [Finset.sum_sub_distrib,sub_le_iff_le_add,add_comm]
  exact hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : δ/4 ≤ δ) (price_pos ha hC0).le) ht) (sq_nonneg _)))

end SquareTJ.Large31
