-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainCaps
public import SquareTJ.GainJumpInt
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


open Filter Topology

/-- Wall jumps only, at the dyadic level and line cutoff used below. -/
def JumpEstimate (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∀ᶠ R : ℝ in atTop, ∀ l : ℕ,
      R^((1:ℝ)/3+c) ≤ l → (l:ℝ) ≤ R^(1-c) →
      ∀ [Mesh] (L : ℕ) [NeZero L], R^(1-c/2) ≤ L →
      ∀ F : Fam L, (∀ Y, IsHoleFamily Y (F Y)) →
      Covers (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.jump)
        ((1+6*δ)*gradMean b l (wallK l) F + δ*(kinG F + holeG F/R^2))

/-- An eventual estimate on integer side lengths is uniform in the allowed
interval of side lengths for large R. -/
lemma uniform_cells {c : ℝ} (hc : 0 < c) {P : ℕ → Prop} (h : ∀ᶠ l in atTop, P l) :
    ∀ᶠ R : ℝ in atTop, ∀ l : ℕ, R^((1:ℝ)/3+c) ≤ l → P l := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ) < 1/3+c by positivity)).eventually
    (eventually_ge_atTop (m:ℝ))] with R hr
  intro l hl
  exact hm l (by exact_mod_cast le_trans hr hl)

lemma uniform_rates {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) (b : ℕ) (P Q : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ l : ℕ, R^((1:ℝ)/3+c) ≤ l →
    P*energyRate δ l ≤ δ ∧ Q*weakRate l ≤ (δ/4)^3 ∧
    ∀ L : ℕ, 2*l ≤ L → ManyLines b l (levels l) (lineTol l) (wallK l) L ∧
      lineTol l ≤ 1/2 ∧ 4*lineTol l*l ≤ ((2^(levels l-1):ℕ):ℝ) ∧ 1 ≤ 3 * wallK l^2 * l^2 := by
  have he := (energy_rate_zero δ).const_mul P
  have hw := (weak_rate_zero.const_mul Q).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [mul_zero] at he hw
  refine uniform_cells hc ?_
  filter_upwards [he.eventually (gt_mem_nhds hd),
    hw.eventually (gt_mem_nhds (show 0 < (δ/4)^3 by positivity)),many_lines b]
    with l he' hw' hl
  exact ⟨le_of_lt he',le_of_lt hw',hl⟩

lemma jump_by_mean [Mesh] {l b : ℕ} {δ R : ℝ} (F : Fam L) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (h : rowSum (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.jump) ≤
      (1+6*δ) * ∑ v, ∑ Y, avgG l v F b (wallK l) Y + (L:ℝ)^2 * (δ*(kinG F + holeG F/R^2))) :
    Covers (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.jump)
        ((1+6*δ)*gradMean b l (wallK l) F + δ*(kinG F + holeG F/R^2)) := by
  refine covers_of_mean ?_ ?_
  · intro v Y
    exact integrable_finsetSum Finset.univ fun a _ => jump_int b l (levels l) (lineTol l) (wallK l) F v Y a (hf Y)
  · unfold gradMean
    rw [mul_add,mul_left_comm ((L:ℝ)^2) (1+6*δ),volume_cancel]
    exact h

end SquareTJ.Large31
