-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.GainFluxTerms
public import SquareTJ.GainFactors
public import SquareTJ.GainJumpGoal
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.Large31

open Filter Topology

namespace FluxConstants

variable (C : FluxConstants)

lemma cap_price {l : ℝ} (hl : 0 < l) (b K d k t θ ε X n : ℝ) :
    (C.caps b l K k t X n).price b l K d k t θ ε =
      C.kineticPart b d k t θ ε (1/l) (t*K^2) (K^2/l) (t*K) (K/l) * X +
        C.holePart d k * (n/l^6) := by
  simp only [caps,FluxTerms.price]
  rw [outer_factor l d k t C.ampl C.pair C.broad X n hl,
    middle_factor l (d/32) θ t K k ε C.gap C.full C.mean C.weight C.dip C.flip C.point X n hl,
    inner_factor l (d/32) k t b C.flip C.sing C.dip C.shift C.ampl C.pair C.noise C.bond C.step X n hl]
  unfold kineticPart holePart
  dsimp only
  simp only [show 72/l = 72*(1/l) by ring]
  ring

lemma hole_limit (d : ℝ) :
    Tendsto (fun l : ℕ => C.holePart d (wallK l)) atTop (𝓝 (C.holePart d 0)) := by
  have hk : Tendsto (fun l : ℕ => wallK l) atTop (𝓝 0) :=
    (inv_log_pow (by decide : 3 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact ((show Continuous (C.holePart d) by unfold holePart; fun_prop).tendsto _).comp hk

lemma bound_price {l R ε D : ℝ} (hl : 0 < l) (hr : 0 < R)
    (u v k n : ℝ) (hu : u ≤ ε) (hv : v ≤ D) (hk : 0 ≤ k) (hn : 0 ≤ n)
    (h : D*R^2 ≤ ε*l^6) :
    u*k + v*(n/l^6) ≤ ε*(k + n/R^2) := by
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right hu hk)
    ((mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hn]

lemma cap_small {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) (b : ℕ) (d : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ l : ℕ, R^((1:ℝ)/3+c) ≤ l →
      ∀ k n : ℝ, 0 ≤ k → 0 ≤ n →
      let t := lineTol l
      let κ := wallK l
      let B := 4*(b:ℝ)+3
      (C.caps B l (levels l) κ t k n).price B l (levels l) d κ t (fraction b l) (loss b l) ≤
        ε*(k + n/R^2) := by
  let D := C.holePart d 0 + 1
  have hv := (C.hole_limit d).eventually (gt_mem_nhds (show C.holePart d 0 < D by unfold D; linarith))
  have hu := (C.rate_zero b d).eventually (gt_mem_nhds he)
  filter_upwards [uniform_cells hc hu,uniform_cells hc hv,hole_scales hc he D,
    eventually_gt_atTop (0:ℝ)] with R hu' hv' h hr
  intro l hl k n hk hn
  have hl' : (0:ℝ) < l := lt_of_lt_of_le (by positivity) hl
  dsimp only
  rw [cap_price C hl']
  exact bound_price hl' hr _ _ k n (le_of_lt (hu' l hl)) (le_of_lt (hv' l hl)) hk hn (h l hl)

end FluxConstants

end SquareTJ.Large31
