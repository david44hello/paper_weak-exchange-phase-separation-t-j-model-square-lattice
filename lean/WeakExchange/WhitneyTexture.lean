-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Whitney
public import WeakExchange.Texture
import Mathlib

/-! # The texture bound for the periodic Whitney average -/

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardFerro HubbardSurface Whitney

variable {d : Dim} {L kc : ℕ} [NeZero L]

theorem whitney_markov (hL : 2^kc ∣ L) (ς : ℝ) (E : Finset (Sites d L)) :
    IsMarkovKernel E (whitneyKernel d L ς kc E) where
  nonneg := whitneyKernel_nonneg ς kc E
  symm := whitneyKernel_comm ς kc E
  zero_left := fun _ hx y => whitneyKernel_eq_zero_of_notMem_left hx y
  row_sum_le_one := fun _ hx => (sum_whitneyKernel_eq_one hL hx).le
  row_sum_eq_one := fun _ hx => sum_whitneyKernel_eq_one hL hx

theorem whitney_application {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (ς : ℝ) (kc : ℕ) (E : Finset (Sites d L)) (F : Sites d L → H) (x : Sites d L) :
    avgOp E (whitneyKernel d L ς kc E) F x = whitneyS d L ς kc E F x :=
  (whitneyS_eq_sum_kernel ς kc E F x).symm

/-- Lemma 10.1 for the kernel defined by averaging shifted projections.
The same bound applies to the full set, in which case a distance scale
to the complement need not be chosen. -/
theorem texture_of_whitney {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (hL : 2^kc ∣ L) (ς : ℝ) (E E₁ : Finset (Sites d L)) (χ : Sites d L → Spinor)
    (F : Sites d L → SpinorVec H) :
    let S := whitneyKernel d L ς kc E
    ∑ e ∈ bonds d L E₁, ‖textureGM E S χ F e.1 - textureGM E S χ F e.2‖ ^ 2 ≤
      2 * ∑ e ∈ bonds d L E₁, ‖whitneyS d L ς kc E F e.1 - whitneyS d L ς kc E F e.2‖ ^ 2 +
        648 * ∑ e ∈ bonds d L E₁,
          ‖textureN E S χ e.1 - textureN E S χ e.2‖ ^ 2 *
            whitneyS d L ς kc E (fun z => ‖F z‖ ^ 2) e.1 := by
  intro S
  have h := lemma_10_1_canonical (whitney_markov hL ς E).toIsAveragingKernel χ F E₁
  simp only [whitney_application] at h
  exact h

end WeakExchange
