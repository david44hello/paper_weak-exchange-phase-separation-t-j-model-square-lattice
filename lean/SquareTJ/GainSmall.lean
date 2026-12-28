-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainWallBudget
public import SquareTJ.GainScales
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

open Filter Topology
open SquareTJ.CrudeGrad (cutSector)

private lemma scale_small {A C l s V E ε : ℝ} (hl : 0 < l) (hs : 0 < s)
    (hV : 0 ≤ V) (hE : 0 ≤ E) (h : 24*A*C * Real.log l ^ 12 * l ≤ ε * s) :
    A/s * (24/l * (V * (C/(wallK l)^4 * (l^2*E)))) ≤ V * (ε * E) := by
  have hc : C / (wallK l)^4 = C * Real.log l ^ 12 := by
    unfold wallK
    rw [div_eq_mul_inv, ← pow_mul, inv_pow, inv_inv]
  rw [hc]
  calc _ = V * ((24*A*C * Real.log l ^ 12 * l / s) * E) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr h) hE) hV

/-- The entire wall budget is negligible in the line estimate, uniformly
across the allowed range of l and of the initial separation s. -/
theorem wall_small {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (r : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ [Mesh] (l L : ℕ) [NeZero L] (s q : ℝ),
      R^((1:ℝ)/3+c) ≤ l → (l:ℝ) ≤ R^(1-c) → R^(1-c/2) ≤ s →
      s ≤ R → s ≤ L → R ≤ q →
      ∀ χ : Sites .d2 L → ℝ, (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
      (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ B/q) →
      ∀ φ : Wave .d2 L,
      A/s * (24/(l:ℝ) * ∑ w : T2 L, wallBudget l w (wallK l) r (cutSector χ φ)) ≤
        (L:ℝ)^2 * (ε * totalCost R q χ φ) := by
  obtain ⟨C,hC,h⟩ := wall_budget_mean B r
  filter_upwards [eventually_ge_atTop (1:ℝ),large_sizes hc 4000 (by norm_num) 5,
    log_scale hc he (24*A*C) (by positivity) 12] with R hR hsize hscl
  intro M l L _ s q hlo hhi hstep hsr hsL hq χ hχ hLip φ
  obtain ⟨hl5,hl1,hk,hk1,hls,_,hrl⟩ := hsize l s hlo hhi hstep
  have hl : 5 ≤ l := by exact_mod_cast hl5
  have hL : 4000*l ≤ L := by exact_mod_cast hls.trans hsL
  have hlr : (0:ℝ) < l := by linarith
  have hs : 0 < s := by linarith
  have hq0 : 0 < q := by linarith
  have hu := @h M l L _ (by omega) hL (wallK l) R q hk hk1 (by linarith) hrl
    (by positivity) χ hχ hLip φ
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))
      (scale_small hlr hs (sq_nonneg _) (totalCost_nn ..) (hscl l s hl1 hhi hstep))

end SquareTJ.Large31
