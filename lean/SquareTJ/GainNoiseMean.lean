-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainNoise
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


/-- Total cost of the uncertainty at walls for any allowed endpoint rule.
The mean may be set to zero in any additional cells. -/
theorem integrated_noise : ∃ C : ℝ, 0 < C ∧
    ∀ [Mesh] (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (F : Fam L) (a : Fin 2),
      5 ≤ l → 4*l ≤ L → (∀ Y, IsHoleFamily Y (F Y)) →
    ∀ n : Finset (T2 L) → (T2 L → Label (T2 L)) → T2 L → ℂ,
      (∀ Y ω, AverageNoise l v Y ω (nAmp l v Y (F Y) ω) (n Y ω)) →
      (∑ Y, ∫ ω, (∑ x, (‖n Y ω (wallCell l v a x false)‖ + ‖n Y ω (wallCell l v a x true)‖)^2)
        ∂allMeasure (T2 L) (T2 L)) ≤ C/(l:ℝ)^2 * holeG F := by
  obtain ⟨C,hC,hn⟩ := noise_size
  refine ⟨48*C,by positivity,?_⟩
  intro _ L _ l v F a hl hL hf n hmean
  let H (Y : Finset (T2 L)) (x : T2 L) (ω : T2 L → Label (T2 L)) :=
    selfNoise l v Y ω (nAmp l v Y (F Y) ω) x
  have h (Y x) : Integrable (H Y x) (allMeasure (T2 L) (T2 L)) ∧
      (∫ ω, H Y x ω ∂allMeasure (T2 L) (T2 L)) ≤ C/(l:ℝ)^2 * sqn (F Y x) :=
    hn L l v Y (F Y) (cellIdx l v x) x hl hL (valid_cellIdx l (by omega) (by omega) v x) (hf Y)
  unfold holeG
  rw [mul_div_assoc, mul_assoc,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hi := integrable_finsetSum Finset.univ fun x _ => (h Y x).1
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun x _ => sq_nonneg _) (hi.const_mul 48)
    (Filter.Eventually.of_forall fun ω =>
      avg_noise_total l v Y ω _ _ (by omega) (by omega) (hmean Y ω) a)).trans ?_
  erw [integral_const_mul,integral_finsetSum _ fun x _ => (h Y x).1]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => (h Y x).2

end SquareTJ.Large31
