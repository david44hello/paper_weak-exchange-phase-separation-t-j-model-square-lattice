-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainWideRow
public import SquareTJ.GainBill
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


lemma cover_mesh [Mesh] (W : Window) (l : ℕ) (F : Fam L) (B : ℝ)
    (h : Covers (fun v Y ω => ∑ a, layerQ l v ω W.δ W.n W.s a (amplAt l v Y (F Y) ω)) B) :
    ∑ v, meshQ W l v F ≤ (L:ℝ)^2 * B := by
  obtain ⟨H,hH,hi,hs⟩ := h
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) hs
  rw [← integral_finsetSum _ fun Y _ => hi v Y]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
    (integrable_finsetSum _ fun Y _ => hi v Y)
    (Filter.Eventually.of_forall fun ω => Finset.sum_le_sum fun Y _ => hH v Y ω)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    HubbardPlane.scaleAvg_nonneg _ _ fun _ =>
      HubbardPlane.torQ_nonneg _ _ _ (direction_unit l v ω) _ _

def weakWeight (d l : ℝ) := 1 / d^3 / l
def markWeight (d s : ℝ) := 1 / d / s

/-- Sum over both directions before measuring. The same numerical bound
works for the full tolerance range, including the shortest allowed windows. -/
theorem mesh_le_cost : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (b l K : ℕ) (θ κ δ : ℝ) (F : Fam L) (W : Window) (B : Bill),
    0 < δ → δ ≤ 1/4 → 1 ≤ δ^3 * W.n → 1 ≤ W.n → 1 ≤ W.s → W.δ = 1/16 →
    5 ≤ l → 0 < κ → κ ≤ (δ/4)^2 → (l:ℝ)/(δ/4)^4 ≤ W.s →
    2^(W.n+3)*W.s ≤ L → 2*l ≤ L → 3 ≤ num l L →
    Paid (bothAt b l K θ κ F) B →
    ∑ v, meshQ W l v F ≤ (L:ℝ)^2 *
      B.cost C (δ/4) (weakWeight (δ/4) l) (markWeight (δ/4) W.s) κ l W.s := by
  obtain ⟨C,hC,h⟩ := row_price_quarter
  refine ⟨C,hC,?_⟩
  intro _ L _ b l K θ κ δ F W B hd hd' hn hn1 hs hδ hl hk hk' hls hL hL' h3 hp
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hsr : (0:ℝ) < W.s := by exact_mod_cast hs
  let d := δ/4
  have hd0 : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1/16 := by unfold d; linarith
  have hn' : 1/d^3 ≤ 64 * W.n := by
    rw [div_le_iff₀ (by positivity)]
    unfold d
    linarith only [hn]
  have hw : 0 < weakWeight d l := by unfold weakWeight; positivity
  have hb : 0 < markWeight d W.s := by unfold markWeight; positivity
  have hw' : 1/d^3 ≤ weakWeight d l * l := by unfold weakWeight; rw [div_mul_cancel₀ _ hlr.ne']
  have hb' : 1 ≤ d * markWeight d W.s * W.s := by unfold markWeight; field_simp; exact le_rfl
  apply cover_mesh
  refine (hp.cost (show 0 ≤ C by linarith) hd0 hw.le hb.le κ l W.s hlr.le hsr.le).weaken ?_ le_rfl
  intro v Y ω
  rw [hδ,bothAt,Bill.cost_both]
  refine Finset.sum_le_sum fun a _ => ?_
  exact h L l (8*b+4) κ v Y ω a
    (gl31 b l K θ κ v Y (F Y) ω a) (gr31 b l K θ κ v Y (F Y) ω a)
    (n31 b l κ v Y (F Y) ω) (amplAt l v Y (F Y) ω) d W.n W.s _ _
    hd0 hd1 hn' hn1 hs hl hk hk' hls hL hL' h3 hw' hw hb hb'

end SquareTJ.Large31
