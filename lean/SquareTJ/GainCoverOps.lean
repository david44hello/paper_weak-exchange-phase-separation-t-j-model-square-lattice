-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainFluxTerms
public import SquareTJ.GainNoiseCover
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

/-- An estimate with a common bound at every translation. -/
lemma all_shifts_cover {p : RowFn L} {A : ℝ}
    (h : ∀ v, (∀ Y, Integrable (p v Y) μ) ∧ ∑ Y, ∫ ω, p v Y ω ∂μ ≤ A) :
    Covers p A := by
  refine covers_of_mean (fun v => (h v).1) ?_
  refine (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => (h v).2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_square]

lemma one_dir_cover (p : Fin 2 → RowFn L) {A : ℝ}
    (hi : ∀ v Y a, Integrable (p a v Y) μ)
    (hp : ∀ v Y a ω, 0 ≤ p a v Y ω)
    (h : ∑ v, ∑ Y, ∑ a, ∫ ω, p a v Y ω ∂μ ≤ (L:ℝ)^2 * A) (a : Fin 2) :
    Covers (p a) A := by
  refine covers_of_mean (fun v Y => hi v Y a) ?_
  refine le_trans (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun Y _ => ?_) h
  exact Finset.single_le_sum (f := fun i => ∫ ω, p i v Y ω ∂μ)
    (fun i _ => integral_nonneg (hp v Y i)) (Finset.mem_univ a)

lemma range_cover {B : ℝ} (f : ℕ → RowFn L) (r : ℕ) (hi : ∀ i v Y, Integrable (f i v Y) μ)
    (h : ∀ i, rowSum (f i) ≤ (L:ℝ)^2 * B) :
    Covers (fun v Y ω => ∑ i ∈ Finset.range r, f i v Y ω) ((r:ℝ)*B) := by
  refine covers_of_mean (fun v Y => integrable_finsetSum _ fun i _ => hi i v Y) ?_
  unfold rowSum
  have he (v Y) := integral_finsetSum (Finset.range r) fun i _ => hi i v Y
  simp_rw [he]
  rw [← Finset.sum_product', Finset.sum_comm]
  have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.range r) => h i
  simp only [rowSum,← Finset.sum_product'] at hh
  rw [← Finset.sum_product']
  refine hh.trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm]

lemma simple_cover {p : RowFn L} {A : ℝ}
    (h : (∀ v Y, Integrable (p v Y) μ) ∧ rowSum p ≤ (L:ℝ)^2*A) : Covers p A :=
  covers_of_mean h.1 h.2

end SquareTJ.Large31
